-- Prove2me | Theorems.hex_5e.hex_fc.Thm_SimpleOmega94_halving_subround_prep
-- name    : SimpleOmega94.halving_subround_prep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T17:00:57.481275+00:00
-- url     : https://prove2.me/theorems/5efc8a85-ab88-59d0-8a35-6633c1ed525f
-- title:
--   Static Host Graph, Greedy Packing, and Expected Wire Contraction for One Halving Subround
-- statement:
--   **Subround Host Graph, Greedy Pack Assignment, and Expected Wire-Width Contraction (Proposition 7.4, Step 1):**
--
--   For any gadget contraction constant $\lambda \in (0, 2)$ ($\rho_{\mathrm{sub}} := 1 - \frac{2 - \lambda}{32}$) and active degree bound $\Delta \ge 1$, given an input masked network on $H$ positions and $2^\mu$ blocks (`r = 2^ϱ`, `μ_out = μ - ϱ`) equipped with an XOR-linear permutation family `αPerm` and colony depths `colDepth` from `halving_colonies_and_bases` Part (3), we construct the static output host multigraph on $3 r H$ positions (`originPos`, `isFrozen_out`, `E_out`, `src_out`, `dst_out`, `shift_out`, independent of gadget branch $b$ and output block $x'$) and prove:
--
--   1. **Static host-graph bounds and walk realization:** No frozen–frozen edges, active degree $\le c_{\mathrm{deg}}(\Delta)$, full degree $\le D_{\mathrm{full, out}}$ with $\log_2(2 D_{\mathrm{full, out}}) \le c_{\nabla, \mathrm{sub}} \log_2(2 D_{\mathrm{full}})$, host-graph locality `graphDistLe 3`, and explicit existence of a static host edge realizing every valid $3$-step active walk (`stepAct1`) and every valid $1$-tether $+ 1$-active walk (`stepTeth1` $+$ `stepAct1`).
--   2. **Pack binning and greedy assignment invariants:** Every non-zero active thin occurrence gets a pack index `< A`, and the greedy bin-packing assignment `greedyAssign` into the $K_1$ neighbor thick-colony slots obeys exact capacity conservation, `usedH ≤ ttHalfCount`, and pairwise-disjoint cumulative offset intervals.
--   3. **Expected wire-width contraction for the pure-$\mathbb{N}$ objective `savedHalf sub`:** Over uniform `sub = (α, (φ, b₀))`,
--      \[
--        \mathbb{E}_{\mathrm{sub}}\!\left[X - \frac{2 - \lambda}{2}\,\mathrm{savedHalf}(\mathrm{sub})\right]
--        \;\le\; \rho_{\mathrm{sub}}\, X + 2 T + Z_q + \sigma + 2 E_{\mathrm{extra}}.
--      \]

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Preparation theorem for Step 1 of Proposition 7.4 (`halving_subround`):**
Constructs the static output host graph `(3 * r * H, E_out, src_out, dst_out, shift_out)`
(independent of gadget branch `b` and block `x'`) and proves:
1. All static host-graph structural bounds (`Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full)`,
   no frozen--frozen edges, active degree `≤ c_deg`, full degree `≤ D_full_out`, `graphDistLe 3`);
2. Static host-edge realization lemmas for any 3-step active walk (`stepAct1`) and any
   1-tether + 1-active walk (`stepTeth1` + `stepAct1`);
3. Pure combinatorial `packIdx < A`, `packDem < 2 * S_scale * B`, and `greedyAssign` invariants
   (exact capacity conservation, `usedH ≤ ttHalfCount`, and pairwise-disjoint offset intervals);
4. Full expected wire-width contraction for the pure-`ℕ` integer objective `savedHalf sub`:
   `(∑ sub, (X - ((2 - lam) / 2) * savedHalf sub)) / |SubParam| ≤ ρ_sub * X + 2 * T + Z_q + σ + 2 * E_extra`. -/
theorem halving_subround_prep
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 2) :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natToBits {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let ρ_sub : ℝ := 1 - (2 - lam) / 32
    let edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
      if isTeth then 64 * Nat.clog 2 (2 * D_full) else 64 * Nat.clog 2 (2 * Δ)
    let K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p
    let depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)
    let prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)
    let applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
      if rc ≤ sMax then
        if rc ≤ j₁ then
          some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
        else none
      else
        let m := rc - (sMax + 1) + 2
        let d := Nat.log 2 m
        let q := m - 2 ^ d
        if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
          let j₂ := j₁ + d
          some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
        else none
    let relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
      if j₂ ≤ j₁ then j₁ - j₂
      else
        let d := j₂ - j₁
        let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
        (sMax + 1) + (2 ^ d + q - 2)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let affineColor (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
      xor (bitParity ϱ (φ &&& i)) b₀
    ∀ Δ : ℕ, 1 ≤ Δ →
      let s_c : ℕ := 64 * Nat.clog 2 (2 * Δ)
      let K_1 : ℕ := Δ * K_rc s_c
      let A : ℕ := 2 ^ Nat.clog 2 (1024 * (1 + K_1))
      let c_sub : ℕ := 2 * K_1 + 1
      let c_deg : ℕ := 2 * (Δ + 1) ^ 3 * (K_rc s_c) ^ 3
      let c_nabla_sub : ℕ := 512 * (s_c + 10)
      ∀ (H E μ ϱ D_full B u S_scale b_gad : ℕ) (σ : ℝ),
        1 ≤ ϱ → ∀ (hϱμ : ϱ ≤ μ), Δ ≤ D_full → 1 ≤ u → u ≤ B →
        1 ≤ b_gad → (2 * b_gad) ∣ u →
        1 ≤ S_scale → c_sub ≤ 2 ^ ϱ →
        ((c_sub * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
        ∀ (isFrozen : Fin H → Bool)
          (src dst : Fin E → Fin H)
          (shift : Fin E → (Fin μ → Bool))
          (width : Fin E → (Fin μ → Bool) → ℕ)
          (loadNat : Fin H → (Fin μ → Bool) → ℕ)
          (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
          (tethInc : Fin H → Fin D_full → Option (Fin E × Bool)),
          let r : ℕ := 2 ^ ϱ
          let μ_out : ℕ := μ - ϱ
          let s_teth : ℕ := 64 * Nat.clog 2 (2 * D_full)
          let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
          let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
          let highBits (x : Fin μ → Bool) : Fin μ_out → Bool := fun j => x ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩
          let lowBits (x : Fin μ → Bool) : Fin ϱ → Bool := fun j => x ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩
          let joinVec (g : Fin μ_out → Bool) (i : Fin ϱ → Bool) : Fin μ → Bool :=
            fun j => if h : j.1 < ϱ then i ⟨j.1, h⟩ else g ⟨j.1 - ϱ, Nat.sub_lt_sub_right (Nat.le_of_not_lt h) j.2⟩
          let xOf (g : Fin (2 ^ μ_out)) (i : Fin r) : Fin μ → Bool :=
            joinVec (natToBits g.1) (natToBits i.1)
          let shiftHi (e : Fin E) : Fin (2 ^ μ_out) :=
            ⟨bitsToNat (highBits (shift e)), bitsToNat_lt _⟩
          let shiftLo (e : Fin E) : Fin r :=
            ⟨bitsToNat (lowBits (shift e)), bitsToNat_lt _⟩
          let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
          let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
          let X : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true),
              ∑ x : Fin μ → Bool, width e x
          let T : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => isTether e = true),
              ∑ x : Fin μ → Bool, width e x
          let Z_q : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v => isFrozen v = true),
              ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
          let E_extra : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v => isFrozen v = false),
              ∑ x : Fin μ → Bool,
                ((loadNat v x - S_scale * (outWidth v x + inWidth v x) : ℕ) : ℝ)) /
              (S_scale : ℝ)
          let graphDistLe (d : ℕ) (u₀ v₀ : Fin H) : Prop :=
            ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
              len ≤ d ∧ walk 0 = u₀ ∧ walk (Fin.last len) = v₀ ∧
              ∀ j : Fin len, ∃ e : Fin E,
                (src e = walk j.castSucc ∧ dst e = walk j.succ) ∨
                (dst e = walk j.castSucc ∧ src e = walk j.succ)
          (∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)) →
          (∀ v : Fin H, isFrozen v = false →
            ∀ (e : Fin E) (isDst : Bool),
              (isActEdge e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin Δ, actInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ v : Fin H,
            ∀ (e : Fin E) (isDst : Bool),
              (isTether e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ e x, isActEdge e = true → u ∣ width e x) →
          (∀ v x, loadNat v x ≤ S_scale * B) →
          (∀ v x, isFrozen v = false →
            S_scale * (outWidth v x + inWidth v x) ≤ loadNat v x) →
          ∀ (αPerm : Fin (r - 1) → Equiv.Perm (Fin r))
            (colDepth : Fin (r - 1) → Fin H → Fin (2 ^ μ_out) → Fin r → ℕ),
            (∀ α (i₁ i₂ : Fin r),
              (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
                (αPerm α i₁).1 ^^^ (αPerm α i₂).1) →
            (∀ α v g i,
              let j := colDepth α v g i
              j ≤ ϱ ∧
              (∑ i' ∈ Finset.univ.filter (fun i' : Fin r =>
                  (αPerm α i').1 >>> (ϱ - j) = (αPerm α i).1 >>> (ϱ - j)),
                loadNat v (xOf g i')) ≤ A * S_scale * B) →
            (∀ α e g i,
              let g' : Fin (2 ^ μ_out) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
              let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
              let j₁ := colDepth α (src e) g i
              let j₂ := colDepth α (dst e) g' i'
              j₁ ≤ j₂ + edgeStep Δ D_full (isTether e) ∧
              j₂ ≤ j₁ + edgeStep Δ D_full (isTether e)) →
            (let colCount (α : Fin (r - 1)) : ℕ :=
               ∑ v : Fin H, ∑ g : Fin (2 ^ μ_out),
                 (Finset.univ.image fun i : Fin r =>
                   let j := colDepth α v g i
                   (j, (αPerm α i).1 >>> (ϱ - j))).card
             (∑ α : Fin (r - 1), (colCount α : ℝ)) / ((r - 1 : ℕ) : ℝ) ≤
               ((H * 2 ^ μ_out : ℕ) : ℝ) +
               (12 / ((A * S_scale * B : ℕ) : ℝ)) *
                 ∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) →
            let SubParam := Fin (r - 1) × (Fin ϱ → Bool) × Bool
            let isZeroAct (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : Bool :=
              !isFrozen v && decide (outWidth v (xOf g i) + inWidth v (xOf g i) = 0)
            let colSlotOf (α : Fin (r - 1)) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              let j := colDepth α v g i
              colSlot j ((αPerm α i).1 >>> (ϱ - j))
            let thinPref (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin r =>
                  isZeroAct v g i' = false ∧
                  affineColor ϱ φ b₀ i'.1 = false ∧
                  colSlotOf α v g i' = colSlotOf α v g i ∧
                  (αPerm α i').1 < (αPerm α i).1),
                loadNat v (xOf g i')
            let packIdx (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              thinPref sub v g i / (S_scale * B)
            let packDem (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl m : ℕ) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                  isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = false ∧
                  colSlotOf α v g i = sl ∧
                  packIdx sub v g i = m),
                loadNat v (xOf g i)
            let edgeWidthAt (e : Fin E) (isDst : Bool) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              if isDst then width e (xorVec (xOf g i) (shift e)) else width e (xOf g i)
            let actWidthAt (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              ∑ aIdx : Fin Δ,
                Option.elim (actInc v aIdx) 0 (fun p => edgeWidthAt p.1 p.2 g i)
            let packHalfCount (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl m : ℕ) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                  isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = false ∧
                  colSlotOf α v g i = sl ∧
                  packIdx sub v g i = m),
                (actWidthAt v g i / u)
            let ttHalfCount (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ)
                (rIdx : Fin K_1) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              let aIdx : Fin Δ := ⟨rIdx.1 / K_rc s_c, Nat.div_lt_of_lt_mul (by
                have h := rIdx.2; dsimp only [K_1] at h; rw [Nat.mul_comm]; exact h)⟩
              let rc : ℕ := rIdx.1 % K_rc s_c
              Option.elim (actInc v aIdx) 0 fun p =>
                let e := p.1; let isDst := p.2
                if bitParity ϱ (φ &&& (shiftLo e).1) = true then 0
                else
                  let v' := if isDst then src e else dst e
                  let g' : Fin (2 ^ μ_out) :=
                    ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                  Option.elim
                    (applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl)
                      (αPerm α (shiftLo e)).1 rc)
                    0 fun jp =>
                      let sl' := colSlot jp.1 jp.2
                      if v' = v ∧ g' = g ∧ sl' = sl then 0
                      else
                        ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                            isZeroAct v g i = false ∧
                            affineColor ϱ φ b₀ i.1 = true ∧
                            colSlotOf α v g i = sl ∧
                            let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
                            colSlotOf α v' g' i' = sl' ∧
                            relCodeOf ϱ s_c (colDepth α v g i) (colDepth α v' g' i')
                              ((αPerm α i').1 >>> (ϱ - colDepth α v' g' i'))
                              (αPerm α (shiftLo e)).1 = rc),
                          (edgeWidthAt e isDst g i / u)
            let greedyAssign (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ) :
                Fin A → Option (Fin K_1 × ℕ) :=
              (Fin.foldl A
                (fun (st : (Fin K_1 → ℕ) × (Fin K_1 → ℕ) × (Fin A → Option (Fin K_1 × ℕ)) × Bool)
                    (m : Fin A) =>
                  let remCap := st.1
                  let usedH := st.2.1
                  let asgn := st.2.2.1
                  let stopped := st.2.2.2
                  let km := packHalfCount sub v g sl m.1
                  let dm := packDem sub v g sl m.1
                  if stopped || decide (km = 0) then st
                  else
                    Option.elim
                      ((List.finRange K_1).find? (fun rIdx => decide (dm ≤ remCap rIdx)))
                      (remCap, usedH, asgn, true)
                      fun rIdx =>
                        (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
                         fun r' => if r' = rIdx then usedH r' + km else usedH r',
                         fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
                         false))
                (fun rIdx => S_scale * u * ttHalfCount sub v g sl rIdx,
                 fun _ => 0,
                 fun _ => none,
                 false)).2.2.1
            let numPairsCol (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ) : ℕ :=
              if isFrozen v then 0
              else ∑ m : Fin A,
                if (greedyAssign sub v g sl m).isSome then packHalfCount sub v g sl m.1 else 0
            let numPairs (sub : SubParam) : ℕ :=
              ∑ v : Fin H, ∑ g : Fin (2 ^ μ_out), ∑ sl : Fin (2 * r), numPairsCol sub v g sl.1
            let ttIntHalf (sub : SubParam) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true ∧ src e = dst e ∧
                  (shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (shiftLo e).1) = false),
                ∑ g : Fin (2 ^ μ_out), ∑ i : Fin r,
                  let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
                  if affineColor ϱ φ b₀ i.1 = true ∧
                     colSlotOf α (src e) g i = colSlotOf α (src e) g i' then
                    width e (xOf g i)
                  else 0
            let savedHalf (sub : SubParam) : ℕ :=
              ttIntHalf sub + numPairs sub * u
            let originPos (v' : Fin (3 * r * H)) : Fin H :=
              ⟨v'.1 / (3 * r), Nat.div_lt_of_lt_mul v'.2⟩
            let isFrozen_out (v' : Fin (3 * r * H)) : Bool := isFrozen (originPos v')
            let mkHostPos (v : Fin H) (sl : ℕ) : Fin (3 * r * H) :=
              ⟨v.1 * (3 * r) + min sl (3 * r - 1), by
                have hr : 0 < 3 * r := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)
                have hmin : min sl (3 * r - 1) < 3 * r :=
                  Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hr Nat.zero_lt_one)
                have h1 : v.1 * (3 * r) + min sl (3 * r - 1) < (v.1 + 1) * (3 * r) :=
                  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hmin (v.1 * (3 * r))) (Nat.add_one_mul v.1 (3 * r)).symm
                have h2 : (v.1 + 1) * (3 * r) ≤ H * (3 * r) := Nat.mul_le_mul_right _ v.2
                exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le h1 h2) (Nat.mul_comm H (3 * r))⟩
            let stepAct1 (α : Fin (r - 1)) (st : Fin H × ℕ × (Fin μ_out → Bool))
                (optA : Option (Fin Δ)) (rc : Fin (K_rc s_c)) :
                Option (Fin H × ℕ × (Fin μ_out → Bool)) :=
              let v := st.1; let sl := st.2.1; let sh := st.2.2
              if isFrozen v = true ∨ !(sl < 2 * r - 1) then none
              else Option.elim optA
                (if rc.1 = 0 then some (v, sl, sh) else none)
                fun aIdx =>
                  Option.elim (actInc v aIdx) none fun p =>
                    let e := p.1; let isDst := p.2
                    let v' := if isDst then src e else dst e
                    Option.elim
                      (applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl)
                        (αPerm α (shiftLo e)).1 rc.1)
                      none fun jp =>
                        if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                          some (v', colSlot jp.1 jp.2, xorVec sh (highBits (shift e)))
                        else none
            let stepTeth1 (α : Fin (r - 1)) (v_f : Fin H) (sl_f : ℕ)
                (tIdx : Fin D_full) (rc_t : Fin (K_rc s_teth)) :
                Option (Fin H × ℕ × (Fin μ_out → Bool)) :=
              if isFrozen v_f = false ∨ !(sl_f < 2 * r - 1) then none
              else Option.elim (tethInc v_f tIdx) none fun p =>
                let e := p.1; let isDst := p.2
                let v_a0 := if isDst then src e else dst e
                Option.elim
                  (applyRelCode ϱ s_teth (depthOfSlot sl_f) (prefixOfSlot sl_f)
                    (αPerm α (shiftLo e)).1 rc_t.1)
                  none fun jp =>
                    if jp.1 ≤ ϱ ∧ jp.2 < 2 ^ jp.1 then
                      some (v_a0, colSlot jp.1 jp.2, highBits (shift e))
                    else none
            ∃ (E_out : Fin (r - 1) → ℕ) (D_full_out : ℕ)
              (src_out dst_out : ∀ α, Fin (E_out α) → Fin (3 * r * H))
              (shift_out : ∀ α, Fin (E_out α) → (Fin μ_out → Bool)),
              let isActEdge_out (α : Fin (r - 1)) (e' : Fin (E_out α)) : Bool :=
                !isFrozen_out (src_out α e') && !isFrozen_out (dst_out α e')
              -- (1) Static host-graph structural bounds
              Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full) ∧
              (∀ α,
                (∀ e', ¬(isFrozen_out (src_out α e') = true ∧ isFrozen_out (dst_out α e') = true)) ∧
                (∀ v', isFrozen_out v' = false →
                  (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ src_out α e' = v')).card +
                  (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ dst_out α e' = v')).card ≤ c_deg) ∧
                (∀ v',
                  (Finset.univ.filter (fun e' => src_out α e' = v')).card +
                  (Finset.univ.filter (fun e' => dst_out α e' = v')).card ≤ D_full_out) ∧
                (∀ e', graphDistLe 3 (originPos (src_out α e')) (originPos (dst_out α e'))) ∧
                -- Existence of host edge for any valid 3-step active walk
                (∀ (v₀ : Fin H) (sl₀ : ℕ) (st1 st2 st3 : Fin H × ℕ × (Fin μ_out → Bool))
                   (oa1 oa2 oa3 : Option (Fin Δ)) (rc1 rc2 rc3 : Fin (K_rc s_c)),
                  stepAct1 α (v₀, sl₀, fun _ => false) oa1 rc1 = some st1 →
                  stepAct1 α st1 oa2 rc2 = some st2 →
                  stepAct1 α st2 oa3 rc3 = some st3 →
                  ∃ e' : Fin (E_out α),
                    src_out α e' = mkHostPos v₀ sl₀ ∧
                    dst_out α e' = mkHostPos st3.1 st3.2.1 ∧
                    shift_out α e' = st3.2.2) ∧
                -- Existence of host edge for any valid 1-tether + 1-active walk
                (∀ (v_f : Fin H) (sl_f : ℕ) (st1 st2 : Fin H × ℕ × (Fin μ_out → Bool))
                   (tIdx : Fin D_full) (rc_t : Fin (K_rc s_teth))
                   (oa : Option (Fin Δ)) (rc_a : Fin (K_rc s_c)),
                  stepTeth1 α v_f sl_f tIdx rc_t = some st1 →
                  stepAct1 α st1 oa rc_a = some st2 →
                  ∃ e' : Fin (E_out α),
                    src_out α e' = mkHostPos v_f sl_f ∧
                    dst_out α e' = mkHostPos st2.1 st2.2.1 ∧
                    shift_out α e' = st2.2.2)) ∧
              -- (2) Pack index and greedy assignment invariants
              (∀ sub v g i, isFrozen v = false → isZeroAct v g i = false → packIdx sub v g i < A) ∧
              (∀ sub v g sl, isFrozen v = false →
                (∀ rIdx : Fin K_1,
                  (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, greedyAssign sub v g sl m = some (rIdx, off)),
                    packDem sub v g sl m.1) ≤ S_scale * u * ttHalfCount sub v g sl rIdx) ∧
                (∀ rIdx : Fin K_1,
                  (∑ m ∈ Finset.univ.filter (fun m : Fin A => ∃ off, greedyAssign sub v g sl m = some (rIdx, off)),
                    packHalfCount sub v g sl m.1) ≤ ttHalfCount sub v g sl rIdx) ∧
                (∀ m rIdx off, greedyAssign sub v g sl m = some (rIdx, off) →
                  off + packHalfCount sub v g sl m.1 ≤ ttHalfCount sub v g sl rIdx ∧
                  off = ∑ j ∈ Finset.univ.filter (fun j : Fin A =>
                      j.1 < m.1 ∧ ∃ o, greedyAssign sub v g sl j = some (rIdx, o)),
                    packHalfCount sub v g sl j.1)) ∧
              -- (3) Expectation bound for the pure-`ℕ` objective `savedHalf sub`
              ((∑ sub : SubParam, ((X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ))) /
                (Fintype.card SubParam : ℝ) ≤
                ρ_sub * (X : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra) := by
  sorry

end SimpleOmega94
