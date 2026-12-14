-- Prove2me | Theorems.hex_53.hex_ec.Thm_SimpleOmega94_local_conc_step5
-- name    : SimpleOmega94.local_conc_step5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T18:23:22.949153+00:00
-- url     : https://prove2.me/theorems/53ec5526-5bf5-549f-b6c6-2d5e087c0dd7
-- title:
--   Fixed-Universe Coupled Frobenius Motion, Seam Crossing Arrival, and Chunk Splitting
-- statement:
--   This helper theorem exports three reusable algebraic engines on a fixed site universe $\mathrm{Fin}\,S$ for the multi-cell round-motion phase of Lemma 7.5 (`SimpleOmega94.local_arity_concentration`), letting $\mathrm{twoPt}$ denote the universal two-point fusion coefficients from `cauchy_cluster_fusion` and $\mathrm{seamShiftZ}$ denote the universal seam-shift coefficients from `local_conc_step1`:
--
--   1. **Fixed-universe coupled $(A, B)$ Frobenius departure motion `(5a)`:** Over a field $K / \mathbb{F}_p$ with Frobenius power $P = p^{e_P}$, injective sites $\zeta : \mathrm{Fin}\,S \to K$, an active subset $\mathrm{active} \subseteq \mathrm{Fin}\,S$ containing distinct $v, o_c$, a seam subset $\mathrm{seams} \subseteq \mathrm{active} \setminus \{v, o_c\}$, and cutoff $L_{\mathrm{cut}} \ge 1$, there exist residue coefficients $w_{\mathrm{res}} : \mathrm{Fin}\,S \to \mathbb{Z} \to K$ such that for all twin-parity strict-partition powers $I_A, I_B$ supported on $\mathrm{active}$, the product of $2R$ Schur Pfaffians at $\zeta^P$ and $2R'$ Schur Pfaffians at $\zeta$ expands over destination sites $u \in \mathrm{active} \setminus \{v\}$ and parity-preserving energies $(E'_A, E'_B)$ obeying
--      $$
--      P E'_A + E'_B \;\le\; P(E_A(u) + E_A(v)) + E_B(u) + E_B(v) + 2 J_{\max}(u)
--      $$
--      into two-point fusions of site $v$ into site $u$ (with site $v$ emptied) while preserving twin parity and canceling all site-reordering Pfaffian signs.
--
--   2. **Fixed-universe seam crossing and arrival motion `(5b)`:** Over any field $K$ with injective sites $t : \mathrm{Fin}\,S \to K$, active set $\mathrm{active}$, seam site $e_{\mathrm{arr}} \in \mathrm{seams} \subseteq \mathrm{active} \setminus \{o_c\}$, and arrival cutoff $L_A \ge 1$, for all $M_w, E_{\mathrm{old}}, E_{\mathrm{new}}$ with $E_{\mathrm{new}} + M_w \le E_{\mathrm{old}}$ there exist arrival coefficients $w_{\mathrm{arr}}$ such that summing the two-point fusion of $w_A$ and $a$ into $I_A(e_{\mathrm{arr}})$ against the $2R$-fold Schur Pfaffian over twin-parity $a$ equals the sign factor $\prod_{sp} (-1)^{|w_A(sp)|(|w_A(sp)|+1)/2}$ times a sum over $j \le M_w$, destination $u \in \mathrm{active}$, parity-preserving $E'_A \le E_A(u) + j + 2 J_{\max,\mathrm{arr}}(u)$, twin-parity $y$ weighted by $\mathrm{seamShiftZ}(w_A, y)$, and twin-parity two-point fusion of $y$ into $I_A(u)$.
--
--   3. **Twin-parity chunk-splitting bijection and Cauchy–Schwarz bounds `(5c)`:** For $M_{\mathrm{ch}}, r_0 \ge 1$ and any energy $E$, twin-parity elements of $\mathrm{StrictPartPow}(2 M_{\mathrm{ch}} r_0, E)$ are in explicit slice-preserving bijection with tuples of per-chunk energies summing to $E$ together with $M_{\mathrm{ch}}$ twin-parity elements of $\mathrm{StrictPartPow}(2 r_0, e_j)$. Furthermore, Cauchy–Schwarz holds for finite sums over $\mathbb{N}$ and $\mathbb{R}_{\ge 0}$, yielding
--      $$
--      \sum_{j=0}^{M-1} \lfloor \sqrt{r \cdot e_j} \rfloor \;\le\; \lfloor \sqrt{M r E} \rfloor \qquad \text{whenever } \sum_{j=0}^{M-1} e_j = E.
--      $$
--
--   These fixed-universe identities remove all site-reindexing boilerplate from the multi-cell round-motion induction in Lemma 7.5.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Theorems.hex_02.hex_ce.Thm_SimpleOmega94_local_conc_step3
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 5 (Fixed-universe `Fin S` Step-3 motion, seam crossing + arrival,
chunk-splitting equivalence, and Cauchy–Schwarz width bounds):**
Exports the three reusable algebraic engines for the multi-cell round simulation and final assembly:
- **(5a)** Fixed-universe `Fin S` coupled `(A, B)` Frobenius departure motion (`H(s)` on
  `active : Finset (Fin S)`), canceling all Pfaffian site-reordering signs via twin-parity.
- **(5b)** Fixed-universe `Fin S` two-cell seam crossing + arrival motion (`local_conc_step1`
  seam transposition + `local_conc_step3.3b` parity vanishing + `local_conc_step3.3d` `K(t)`),
  automatically lifting twin-parity `a` and restricting `y` to twin-parity.
- **(5c)** Exact `M_ch`-chunk splitting bijection on twin-parity `StrictPartPow (M_ch * (2 * r₀)) E`
  together with `ℕ`/`ℝ` Cauchy–Schwarz and chunk-width sqrt-sum inequalities. -/
theorem local_conc_step5 :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    -- (5a) Fixed-universe `Fin S` coupled `(A, B)` Frobenius departure motion (`H(s)`)
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (e_P S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (active : Finset (Fin S)) (v o_c : Fin S)
        (_hv : v ∈ active) (_ho : o_c ∈ active) (_hvo : v ≠ o_c)
        (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
        (_ho_seams : o_c ∉ seams) (_hv_seams : v ∉ seams)
        (L_cut : ℕ) (_hL : 1 ≤ L_cut),
      let P : ℕ := p ^ e_P
      let active' : Finset (Fin S) := active.erase v
      let J_max : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_cut - 1) : ℤ)
        else if u ∈ seams then -(L_cut : ℤ) else -1
      ∃ w_res : Fin S → ℤ → K,
        ∀ (R R' : ℕ) (E_A E_B : Fin S → ℕ)
          (I_A : ∀ u : Fin S, StrictPartPow (2 * R) (E_A u))
          (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
          (∀ u : Fin S, u ∉ active → E_A u = 0 ∧ E_B u = 0) →
          (∀ (u : Fin S) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ (u : Fin S) (r : Fin R'),
            (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts (m := fun w => ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => ⟨(I_A w).1 sp, rfl⟩))) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
          ∑ u ∈ active',
            let B_cap : ℕ := Int.toNat ((P * (E_A u + E_A v) + E_B u + E_B v : ℤ) + 2 * J_max u)
            ∑ E'_A : Fin (B_cap / P + 1),
              ∑ E'_B : Fin (B_cap + 1),
                if (P * E'_A.1 + E'_B.1 : ℤ) ≤
                      (P * (E_A u + E_A v) + E_B u + E_B v : ℤ) + 2 * J_max u ∧
                   (P * E'_A.1 + E'_B.1) % 2 = (P * (E_A u + E_A v) + E_B u + E_B v) % 2 then
                  w_res u (((P * E'_A.1 + E'_B.1 : ℤ) -
                    (P * (E_A u + E_A v) + E_B u + E_B v : ℤ)) / 2) *
                  (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                    if ∀ r : Fin R,
                        (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp : Fin (2 * R),
                        (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_A v).1 sp, (2 * i + 1))
                          (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                          ⟨(I_A u).1 sp, rfl⟩ ⟨(I_A v).1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin (2 * R),
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_A w).1 sp, by simp [hw, hv']⟩)))
                    else 0) *
                  (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        pfaffianList (cauchyPairEntry ζ)
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_B w).1 sp', by simp [hw, hv']⟩)))
                    else 0)
                else 0) ∧
    -- (5b) Fixed-universe `Fin S` seam crossing + arrival motion (`step1` + `step3.3b` + `step3.3d`)
    (∀ (K : Type) [Field K] (S : ℕ) (t : Fin S → K) (_ht : Function.Injective t)
        (active : Finset (Fin S)) (e_arr o_c : Fin S)
        (_he : e_arr ∈ active) (_ho : o_c ∈ active) (_hne : o_c ≠ e_arr)
        (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
        (_he_s : e_arr ∈ seams) (_ho_s : o_c ∉ seams)
        (L_A : ℕ) (_hL : 1 ≤ L_A) (M_w E_old E_new : ℕ) (_hle : E_new + M_w ≤ E_old),
      let J_max_arr : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_A - 1) : ℤ)
        else if u ∈ seams then -(L_A : ℤ) else -1
      ∃ w_arr : Fin (M_w + 1) → Fin S → ℤ → K,
        ∀ (R : ℕ) (E_A : Fin S → ℕ)
          (I_A : ∀ u : Fin S, StrictPartPow (2 * R) (E_A u))
          (w_A : StrictPartPow (2 * R) M_w),
          E_A e_arr = E_new →
          (∀ u : Fin S, u ∉ active → E_A u = 0) →
          (∀ (u : Fin S) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R,
            (∑ i ∈ w_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ w_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∑ a : StrictPartPow (2 * R) E_old,
            if ∀ r : Fin R,
                (∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp : Fin (2 * R),
                (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                  (∑ i ∈ w_A.1 sp, (2 * i + 1))
                  (∑ i ∈ a.1 sp, (2 * i + 1))
                  ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R),
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                      else ⟨(I_A w).1 sp, by simp [hw]⟩)))
            else 0) =
          (∏ sp : Fin (2 * R),
            (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
          ∑ j : Fin (M_w + 1),
            if (E_old + E_new + j.1) % 2 = 0 then
              ∑ u ∈ active,
                let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
                ∑ E'_A : Fin (B_cap + 1),
                  if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧
                     E'_A.1 % 2 = (E_A u + j.1) % 2 then
                    w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
                    (∑ y : StrictPartPow (2 * R) j.1,
                      if ∀ r : Fin R,
                          (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                          (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                        (∏ sp : Fin (2 * R),
                          (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1))
                            (∑ i ∈ y.1 sp, (2 * i + 1))
                            ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                        (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                          if ∀ r : Fin R,
                              (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                              (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                            (∏ sp : Fin (2 * R),
                              (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                                (∑ i ∈ y.1 sp, (2 * i + 1))
                                (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                                ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                            (∏ sp : Fin (2 * R),
                              pfaffianList (cauchyPairEntry t)
                                (cauchyVerts
                                  (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                    else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                                  (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                                    else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                          else 0)
                      else 0)
                  else 0
            else 0) ∧
    -- (5c) Chunk-splitting bijection on twin-parity `StrictPartPow` + Cauchy–Schwarz bounds
    ((∀ (M_ch r₀ E : ℕ), 1 ≤ M_ch → 1 ≤ r₀ →
        ∃ eChunk :
          { F : StrictPartPow (2 * (M_ch * r₀)) E //
              ∀ r : Fin (M_ch * r₀),
                (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 } ≃
          Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
            ∀ j : Fin M_ch,
              { F_j : StrictPartPow (2 * r₀) (e.1 j).1 //
                  ∀ r : Fin r₀,
                    (∑ i ∈ F_j.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_j.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 },
          ∀ (F : { F : StrictPartPow (2 * (M_ch * r₀)) E //
              ∀ r : Fin (M_ch * r₀),
                (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 })
            (j : Fin M_ch) (sp : Fin (2 * r₀)),
            ((eChunk F).2 j).1.1 sp =
              F.1.1 ⟨j.1 * (2 * r₀) + sp.1, by
                have hj := j.2; have hsp := sp.2
                have h2 : 2 * (M_ch * r₀) = M_ch * (2 * r₀) := by ring
                rw [h2]
                calc j.1 * (2 * r₀) + sp.1 < j.1 * (2 * r₀) + (2 * r₀) := Nat.add_lt_add_left hsp _
                  _ = (j.1 + 1) * (2 * r₀) := by ring
                  _ ≤ M_ch * (2 * r₀) := Nat.mul_le_mul_right _ hj⟩) ∧
     (∀ {ι : Type} (s : Finset ι) (a : ι → ℕ),
        (∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, (a i) ^ 2) ∧
     (∀ {ι : Type} (s : Finset ι) (a : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) →
        (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2) ∧
     (∀ (M r E : ℕ) (e : Fin M → ℕ), (∑ j : Fin M, e j) = E →
        (∑ j : Fin M, Nat.sqrt (r * e j)) ≤ Nat.sqrt (M * r * E))) := by
  sorry

end SimpleOmega94
