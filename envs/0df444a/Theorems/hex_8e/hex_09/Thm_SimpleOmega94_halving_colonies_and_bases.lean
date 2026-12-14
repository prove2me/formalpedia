-- Prove2me | Theorems.hex_8e.hex_09.Thm_SimpleOmega94_halving_colonies_and_bases
-- name    : SimpleOmega94.halving_colonies_and_bases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T15:03:40.623678+00:00
-- url     : https://prove2.me/theorems/8e09272d-1e07-5cde-a60a-3ae8cc65e008
-- title:
--   Colony marking, base partition, and computable Birkhoff-von Neumann (Proposition 7.4)
-- statement:
--   **Colony Marking, Step-2 Base Partition, and Computable Birkhoff–von Neumann Decomposition (Proposition 7.4):**
--
--   We establish the four combinatorial and probabilistic engines driving Steps 1–3 of Proposition 7.4 (Halving pass):
--
--   1. **Contraction potential and edge step weights:** For every $a \ge 0$ and $N \in \mathbb{N}$, $\sum_{k=0}^{N-1} \min\{a \cdot 2^{-k}, 2^k\} \le 4\sqrt{a}$. Setting $s_e := 64\lceil\log_2(2\Delta)\rceil$ on active edges and $s_e := 64\lceil\log_2(2\nabla)\rceil$ on tethers gives $\sum_{e \ni v} 2^{-s_e/16} \le \frac{1}{8}$ at every vertex, so any nonnegative vector $f$ obeying $f(v) \le \mathrm{base}(v) + \sum_{e \ni v} w_e f(u_e)$ satisfies $\sum_v f(v) \le 2\sum_v \mathrm{base}(v)$.
--   2. **Computable Birkhoff–von Neumann decomposition:** Every $Y \times Y$ nonnegative integer matrix $M$ with row and column sums $\le L$ decomposes via an explicit greedy padding (`bvnPad`) and lexicographic matching extractor (`bvnDecomp`) into $L$ bijections on $\mathrm{Fin}\, Y$ covering every entry $M_{a, j}$.
--   3. **Dyadic colony marking (Step 1):** Propagating marks from heavy intervals (load $> AB$) to ancestors and across edges with step $s_e$ produces maximal unmarked colonies (`colDepth`) of load $\le AB$, edge depth difference $\le s_e$, colony count $Q \le H 2^{\mu - \varrho} + \mathrm{totalMarked}$, and expected marked-node bound
--      \[
--        \mathbb{E}_{\alpha \in \mathbb{F}_r^\times}[\mathrm{totalMarked}(\alpha)] \;\le\; \frac{12}{AB}\,M.
--      \]
--   4. **Step-2 base partition and expected bad-base load:** Running $\varrho + 1$ rounds of pure-$\mathbb{N}$ Bellman–Ford relaxation yields dyadic base lengths $s_v = 2^{e_v} \in [F, r]$ with $|e_u - e_v| \le s_e/2$, $\sum_v N_b / s_v \le (2\sigma + 4M)/(FB)$, and contact capacities $\mathrm{cap}_e$ summing to $\le 2FB$ per base. Under any dual-Fourier mixing family satisfying the $V_k, U_k$ bounds of Lemma 7.3, unmarked bases without overflowing contacts have load $\le 2FB$, and the expected total bad-base load obeys
--      \[
--        \mathbb{E}_{\Theta \in \mathcal{H}}[\mathrm{badLoad}(\Theta)] \;\le\; \Bigl(\frac{3}{F} + 368 F^{-7/8} + \frac{6K_1^2}{F}\Bigr)(M + \sigma).
--      \]

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Colony marking, Step 2 base partition, and computable Birkhoff–von Neumann
for Proposition 7.4 (Halving pass):**
1. Dyadic min-sum bound, edge step weights (`sum_incident_edge_weight_le`), and generic
   contraction-potential bound (`sum_le_two_mul_base_of_contraction`).
2. Pure computable Birkhoff–von Neumann decomposition (`bvnPad`, `bvnDecomp`) decomposing
   any `Y × Y` natural matrix with row and column sums `≤ L` into `L` explicit bijections
   on `Fin Y`.
3. Dyadic colony marking (`colonyMark`, `colonyDepth`) with load `≤ A B`, edge depth
   smoothness `|j₁ - j₂| ≤ edgeStep`, colony count `Q ≤ H 2^{μ - ϱ} + totalMarked`, and
   expected marked-node bound `𝔼_α[totalMarked] ≤ 12 M / (A B)`.
4. Step 2 base partition via pure-`ℕ` `O(log r)`-local Bellman-Ford (`baseExp`), dyadic
   base lengths `s_v = 2^{baseExp v} ∈ [F, r]`, edge smoothness `|j_u - j_v| ≤ edgeStep / 2`,
   `∑ N_b / s_v ≤ (2 σ + 4 M) / (F B)`, contact capacities `capEdge e`, bad-base marking
   (`baseMark`, `isBadBase`), and expected bad-base load bound
   `𝔼_Θ[badBaseLoad] ≤ (3 / F + 368 * F^{-7/8} + 6 K_1² / F) * (M + σ)`. -/
theorem halving_colonies_and_bases :
    let edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
      if isTeth then 64 * Nat.clog 2 (2 * D_full) else 64 * Nat.clog 2 (2 * Δ)
    -- Pure computable Birkhoff–von Neumann decomposition
    let bvnPad (Y L : ℕ) (M : Fin Y → Fin Y → ℕ) : Fin Y → Fin Y → ℕ :=
      Fin.foldl Y (fun R a =>
        Fin.foldl Y (fun R' j =>
          let rSum := ∑ j' : Fin Y, R' a j'
          let cSum := ∑ a' : Fin Y, R' a' j
          let add := min (L - rSum) (L - cSum)
          fun a' j' => if a' = a ∧ j' = j then R' a' j' + add else R' a' j') R) M
    let bvnDecodePerm (Y : ℕ) (hY : 0 < Y) (code : ℕ) (a : Fin Y) : Fin Y :=
      ⟨(code / Y ^ a.1) % Y, Nat.mod_lt _ hY⟩
    let bvnIsValidPerm (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) (code : ℕ) : Bool :=
      (List.finRange Y).all fun a =>
        decide (0 < R a (bvnDecodePerm Y hY code a)) &&
        (List.finRange Y).all fun a' =>
          decide (a = a' ∨ bvnDecodePerm Y hY code a ≠ bvnDecodePerm Y hY code a')
    let bvnFirstCode (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) : ℕ :=
      ((List.range (Y ^ Y)).find? (bvnIsValidPerm Y hY R)).getD 0
    let bvnStep (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) :
        (Fin Y → Fin Y) × (Fin Y → Fin Y → ℕ) :=
      let f := bvnDecodePerm Y hY (bvnFirstCode Y hY R)
      (f, fun a j => if f a = j then R a j - 1 else R a j)
    let bvnDecomp (Y : ℕ) (hY : 0 < Y) (L : ℕ) (M : Fin Y → Fin Y → ℕ) (l : Fin L) :
        Fin Y → Fin Y :=
      (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 (bvnPad Y L M))).1
    -- Pure computable dyadic colony marking table
    let colIntervalLoad (H μ_hi ϱ : ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : ℝ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm i).1 >>> (ϱ - j) = p),
        load v g i
    let colMarkTable (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) : ℕ → ℕ → Fin H → Fin (2 ^ μ_hi) → ℕ → Bool :=
      Nat.rec
        (fun _ v g p => decide (colIntervalLoad H μ_hi ϱ αPerm load v g ϱ p > thresh))
        (fun rem prev r' v g p =>
          if r' ≤ rem then prev r' v g p
          else
            let j := ϱ - (rem + 1)
            decide (colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh) ||
            prev rem v g (2 * p) || prev rem v g (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let g' : Fin (2 ^ μ_hi) :=
                  ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                let τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) g' p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) g' p')
              else false)
    let colMark (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : Bool :=
      colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh ϱ (ϱ - j) v g p
    let colDepth (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (i : Fin (2 ^ ϱ)) : ℕ :=
      ((List.range (ϱ + 1)).find? fun j =>
        !colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j
          ((αPerm i).1 >>> (ϱ - j))).getD ϱ
    -- Pure-`ℕ` `O(log r)`-local Step 2 base exponents & bad-base marking
    let baseExpInit (H μ ϱ fExp : ℕ) (B : ℝ)
        (load : Fin H → Fin (2 ^ μ) → ℝ) (v : Fin H) : ℕ :=
      let muV : ℝ := (∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)
      ((List.range (ϱ + 1)).reverse.find? fun e =>
        decide (fExp ≤ e ∧ ((2 ^ e : ℕ) : ℝ) * muV ≤ ((2 ^ fExp : ℕ) : ℝ) * B)).getD fExp
    let baseExpStep (H E : ℕ) (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
        (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
      let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
        (fun e => eCur (dst e) + stepOf e / 2)
      (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
        (fun e => eCur (src e) + stepOf e / 2)
    let baseExp (H E μ ϱ fExp : ℕ) (src dst : Fin E → Fin H)
        (stepOf : Fin E → ℕ) (B : ℝ) (load : Fin H → Fin (2 ^ μ) → ℝ) : Fin H → ℕ :=
      Nat.iterate (baseExpStep H E src dst stepOf) (ϱ + 1) (baseExpInit H μ ϱ fExp B load)
    let baseSubLoad (H μ ϱ : ℕ)
        (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
        (load : Fin H → Fin (2 ^ μ) → ℝ)
        (v : Fin H) (j p : ℕ) : ℝ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
        load v x
    let baseMarkTable (H E μ ϱ : ℕ)
        (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ)
        (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
        (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ) : ℕ → ℕ → Fin H → ℕ → Bool :=
      Nat.rec
        (fun _ v p => decide (baseSubLoad H μ ϱ θPerm load v ϱ p > thresh))
        (fun rem prev r' v p =>
          if r' ≤ rem then prev r' v p
          else
            let j := ϱ - (rem + 1)
            decide (baseSubLoad H μ ϱ θPerm load v j p > thresh) ||
            prev rem v (2 * p) || prev rem v (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let τs := (θPerm (shift e)).1 >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
              else false)
    let baseMark (H E μ ϱ : ℕ)
        (src dst : Fin E → Fin H) (shift : Fin E → Fin (2 ^ μ)) (stepOf : Fin E → ℕ)
        (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
        (load : Fin H → Fin (2 ^ μ) → ℝ) (thresh : ℝ)
        (v : Fin H) (j p : ℕ) : Bool :=
      baseMarkTable H E μ ϱ src dst shift stepOf θPerm load thresh ϱ (ϱ - j) v p
    -- (1) Dyadic min-sum, edge-step weights, and contraction-potential lemma
    (∀ a : ℝ, 0 ≤ a → ∀ N : ℕ,
      ∑ k ∈ Finset.range N, min (a * ((2 ^ k : ℝ)⁻¹)) (2 ^ k : ℝ) ≤ 4 * Real.sqrt a) ∧
    (∀ {H E : ℕ} (src dst : Fin E → Fin H) (wt : Fin E → ℝ),
      (∀ e, 0 ≤ wt e) →
      (∀ v, (∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e) ≤ 1 / 8) →
      ∀ (f base : Fin H → ℝ), (∀ v, 0 ≤ f v) →
      (∀ v, f v ≤ base v +
        (∑ e ∈ Finset.univ.filter (fun e => src e = v), wt e * f (dst e)) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v), wt e * f (src e))) →
      ∑ v : Fin H, f v ≤ 2 * ∑ v : Fin H, base v) ∧
    (∀ {H E Δ D_full : ℕ}, 1 ≤ Δ → Δ ≤ D_full →
      ∀ (src dst : Fin E → Fin H) (isTeth : Fin E → Bool),
        (∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
              (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ) →
        (∀ v, (Finset.univ.filter (fun e => src e = v)).card +
              (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full) →
        ∀ v : Fin H,
          (∑ e ∈ Finset.univ.filter (fun e => src e = v),
            ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = v),
            ((2 : ℝ) ^ (edgeStep Δ D_full (isTeth e) / 16))⁻¹) ≤ 1 / 8) ∧
    -- (2) Computable Birkhoff–von Neumann decomposition
    (∀ (Y L : ℕ) (hY : 0 < Y) (M : Fin Y → Fin Y → ℕ),
      (∀ a : Fin Y, ∑ j : Fin Y, M a j ≤ L) →
      (∀ j : Fin Y, ∑ a : Fin Y, M a j ≤ L) →
      (∀ l : Fin L, Function.Bijective (bvnDecomp Y hY L M l)) ∧
      (∀ a j : Fin Y,
        M a j ≤ (Finset.univ.filter fun l : Fin L => bvnDecomp Y hY L M l a = j).card)) ∧
    -- (3) Dyadic colony marking & expected colony count
    (∀ {H E μ ϱ Δ D_full : ℕ},
      1 ≤ ϱ → ϱ ≤ μ → 1 ≤ Δ → Δ ≤ D_full →
      ∀ (src dst : Fin E → Fin H) (isTeth : Fin E → Bool)
        (shiftHi : Fin E → Fin (2 ^ (μ - ϱ))) (shiftLo : Fin E → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ (μ - ϱ)) → Fin (2 ^ ϱ) → ℝ)
        (B A : ℝ),
        0 < B → 2 ≤ A →
        (∀ v g i, 0 ≤ load v g i ∧ load v g i ≤ B) →
        (∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
              (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ) →
        (∀ v, (Finset.univ.filter (fun e => src e = v)).card +
              (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full) →
        ∀ (αPerm : Fin (2 ^ ϱ - 1) → Equiv.Perm (Fin (2 ^ ϱ))),
          (∀ α (i₁ i₂ : Fin (2 ^ ϱ)),
            (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
              (αPerm α i₁).1 ^^^ (αPerm α i₂).1) →
          (∀ (j : ℕ), j ≤ ϱ → ∀ (i₁ i₂ : Fin (2 ^ ϱ)), i₁ ≠ i₂ →
            ((Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
              (αPerm α i₁).1 >>> (ϱ - j) = (αPerm α i₂).1 >>> (ϱ - j)).card : ℝ) /
              ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ)⁻¹) →
          let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
          let totalMarked (α : Fin (2 ^ ϱ - 1)) : ℕ :=
            ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)), ∑ j : Fin (ϱ + 1),
              ∑ p : Fin (2 ^ j.1),
                cond (colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf
                  (fun i => αPerm α i) load (A * B) v g j.1 p.1) 1 0
          let colCount (α : Fin (2 ^ ϱ - 1)) : ℕ :=
            ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)),
              (Finset.univ.image fun i : Fin (2 ^ ϱ) =>
                let j := colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g i
                (j, (αPerm α i).1 >>> (ϱ - j))).card
          (∀ α v g i,
            let j := colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g i
            j ≤ ϱ ∧
            colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g j
              ((αPerm α i).1 >>> (ϱ - j)) = false ∧
            colIntervalLoad H (μ - ϱ) ϱ (fun i => αPerm α i) load v g j ((αPerm α i).1 >>> (ϱ - j)) ≤ A * B ∧
            ∀ j' < j, colMark H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) v g j'
              ((αPerm α i).1 >>> (ϱ - j')) = true) ∧
          (∀ α e g i,
            let g' : Fin (2 ^ (μ - ϱ)) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
            let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
            let j₁ := colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) (src e) g i
            let j₂ := colDepth H E (μ - ϱ) ϱ src dst shiftHi shiftLo stepOf (fun i => αPerm α i) load (A * B) (dst e) g' i'
            j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e) ∧
          (∀ α, colCount α ≤ H * 2 ^ (μ - ϱ) + totalMarked α) ∧
          (∑ α : Fin (2 ^ ϱ - 1), (totalMarked α : ℝ)) / ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤
            (12 / (A * B)) * ∑ v : Fin H, ∑ g : Fin (2 ^ (μ - ϱ)), ∑ i : Fin (2 ^ ϱ), load v g i) ∧
    -- (4) Step 2 base partition & expected bad-base load bound
    (∀ {H E μ ϱ Δ D_full fExp K₁ numH : ℕ},
      1 ≤ ϱ → ϱ ≤ μ → 1 ≤ Δ → Δ ≤ D_full →
      1 ≤ fExp → fExp ≤ ϱ →
      Δ * 2 ^ (edgeStep Δ D_full false / 2) ≤ K₁ → 1 ≤ K₁ → 1 ≤ numH →
      ∀ (src dst : Fin E → Fin H) (isTeth : Fin E → Bool) (shift : Fin E → Fin (2 ^ μ))
        (load : Fin H → Fin (2 ^ μ) → ℝ) (edgeW : Fin E → Fin (2 ^ μ) → ℝ)
        (B σ : ℝ),
        0 < B →
        (∀ v x, 0 ≤ load v x ∧ load v x ≤ B) →
        (∀ e x, 0 ≤ edgeW e x ∧ edgeW e x ≤ B) →
        (∀ v x,
          (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v), edgeW e x) +
          (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
            edgeW e ⟨x.1 ^^^ (shift e).1, Nat.xor_lt_two_pow x.2 (shift e).2⟩) ≤ load v x) →
        (∀ v, (Finset.univ.filter (fun e => isTeth e = false ∧ src e = v)).card +
              (Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v)).card ≤ Δ) →
        (∀ v, (Finset.univ.filter (fun e => src e = v)).card +
              (Finset.univ.filter (fun e => dst e = v)).card ≤ D_full) →
        (((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * B) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
        ∀ (θPerm : Fin numH → Equiv.Perm (Fin (2 ^ μ))),
          (∀ idx (x y : Fin (2 ^ μ)),
            (θPerm idx ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩).1 =
              (θPerm idx x).1 ^^^ (θPerm idx y).1) →
          (∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
            let d : ℕ := μ - k
            let Vk (idx : Fin numH) : ℝ :=
              ∑ y : Fin (2 ^ k),
                ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> d = y.1), g x) -
                  ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2
            let Uk (idx : Fin numH) : ℝ :=
              ∑ y : Fin (2 ^ k),
                ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> d = y.1),
                  ∑ x' ∈ (Finset.univ.filter
                    (fun x' : Fin (2 ^ μ) => (θPerm idx x').1 >>> d = y.1)).erase x,
                    g x * g x'
            (∑ idx : Fin numH, Vk idx) / (numH : ℝ) ≤
              (1 + (2 ^ d : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
            (∑ idx : Fin numH, Uk idx) / (numH : ℝ) ≤
              ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
                ((2 ^ d : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) →
          let stepOf : Fin E → ℕ := fun e => edgeStep Δ D_full (isTeth e)
          let F : ℕ := 2 ^ fExp
          let M : ℝ := ∑ v : Fin H, ∑ x : Fin (2 ^ μ), load v x
          let eV : Fin H → ℕ := baseExp H E μ ϱ fExp src dst stepOf B load
          let sV (v : Fin H) : ℕ := 2 ^ eV v
          let jV (v : Fin H) : ℕ := ϱ - eV v
          let capE (e : Fin E) : ℝ :=
            ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) *
              ((min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) +
              ((F : ℝ) * B) / (K₁ : ℝ)
          let contactOver (idx : Fin numH) (e : Fin E) (c : ℕ) : Prop :=
            let eMin := min (eV (src e)) (eV (dst e))
            (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> eMin = c),
              edgeW e x) > capE e
          let isBad (idx : Fin numH) (v : Fin H) (p : ℕ) : Prop :=
            baseMark H E μ ϱ src dst shift stepOf (fun x => θPerm idx x) load (2 * (F : ℝ) * B) v (jV v) p = true ∨
            ∃ (e : Fin E) (c : Fin (2 ^ (μ - min (eV (src e)) (eV (dst e))))),
              isTeth e = false ∧ contactOver idx e c.1 ∧
              let eMin := min (eV (src e)) (eV (dst e))
              ((src e = v ∧ c.1 >>> (eV v - eMin) = p) ∨
               (dst e = v ∧ (c.1 ^^^ ((θPerm idx (shift e)).1 >>> eMin)) >>> (eV v - eMin) = p))
          let badLoad (idx : Fin numH) : ℝ :=
            ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
              @ite ℝ (isBad idx v p.1) (Classical.propDecidable _)
                (baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1) 0
          -- Deterministic base partition bounds
          (∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ) ∧
          (∀ e, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧ eV (dst e) ≤ eV (src e) + stepOf e / 2) ∧
          (∑ v : Fin H, (2 ^ μ : ℝ) / (sV v : ℝ)) ≤ (2 * σ + 4 * M) / ((F : ℝ) * B) ∧
          (∀ v : Fin H,
            (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ src e = v),
              ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * capE e) +
            (∑ e ∈ Finset.univ.filter (fun e => isTeth e = false ∧ dst e = v),
              ((sV v / min (sV (src e)) (sV (dst e)) : ℕ) : ℝ) * capE e) ≤ 2 * (F : ℝ) * B) ∧
          (∀ idx v (p : Fin (2 ^ (μ - eV v))), ¬isBad idx v p.1 →
            baseSubLoad H μ ϱ (fun x => θPerm idx x) load v (jV v) p.1 ≤ 2 * (F : ℝ) * B) ∧
          -- Expected bad-base load bound
          (∑ idx : Fin numH, badLoad idx) / (numH : ℝ) ≤
            (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) + 6 * ((K₁ : ℝ) ^ 2) / (F : ℝ)) *
              (M + σ)) := by
  sorry

end SimpleOmega94
