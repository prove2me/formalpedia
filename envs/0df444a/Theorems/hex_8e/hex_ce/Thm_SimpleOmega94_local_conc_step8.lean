-- Prove2me | Theorems.hex_8e.hex_ce.Thm_SimpleOmega94_local_conc_step8
-- name    : SimpleOmega94.local_conc_step8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T22:00:11.829515+00:00
-- url     : https://prove2.me/theorems/8ece649a-1333-5119-9429-5610e8576fd3
-- title:
--   Local Arity Concentration Step 8: Zero-Clearing Sphere-B Seam Elimination and Scaled Parameter Bounds
-- statement:
--   This helper theorem provides the zero-clearing Sphere-B seam-elimination engine and the $(1 + 5 g)(g + 1)$-scaled parameter/arithmetic package needed for the multi-cell color-round cascade of Lemma 7.5 (`SimpleOmega94.local_arity_concentration`):
--
--   1. **Zero-clearing Sphere-B seam elimination `(8a)`:**
--      - For the universal integer two-point fusion table `twoPt := Classical.choose cauchy_cluster_fusion`, whenever the fused energy satisfies $e' < g$, the empty-base fusion coefficient vanishes identically: $\mathrm{twoPt}(e', g, 0, \emptyset, x, b) = 0$.
--      - Over $K / \mathbb{F}_p$ with injective sites $\zeta : \mathrm{Fin}\,S \to K$, active set $\mathrm{activeB}$, distinct seam and collector sites $e_{\mathrm{seam}}, o_c \in \mathrm{activeB}$, and initial energies $E_B$ supported on $\mathrm{activeB}$ with $E_B(e_{\mathrm{seam}}) = 0$, eliminating a temporary Sphere-B seam insertion of energy $E'_B$ fused via `twoPt` (with width $m_B$ across $2 R'$ species) decomposes into a finite sum over single targets $u \in \mathrm{activeB} \setminus \{e_{\mathrm{seam}}\}$ and target energies $e' \le E_{\mathrm{tot}} + 3 m_B$ with **zero cleared non-seam sites** ($E''_B(w) = E_B(w)$ for all $w \ne u$ and $E''_B(e_{\mathrm{seam}}) = 0$), preserving twin parity across the $R'$ twin pairs and satisfying the weighted potential bound
--        $$
--        E''_B(o_c) + c_w \sum_{w \in \mathrm{activeB} \setminus \{o_c\}} E''_B(w) \;\le\; E_B(o_c) + c_w \sum_{w \in \mathrm{activeB} \setminus \{o_c\}} E_B(w) + c_w m_B
--        $$
--        for every weight $c_w \ge 3$.
--
--   2. **$(1 + 5 g)(g + 1)$-scaled parameter package and cardinality bounds `(8b)`:**
--      - Upgrading `local_conc_step7.2.2` (evaluated at arity exponent $\ell_{\mathrm{ar}} + 1$, with $c = 2(\ell_{\mathrm{ar}} + 1) + 25$), all Sphere-B relay width bounds, frozen-anchor count/max/$L^2$/$L^1$ bounds, active-vertex max-arity bounds (including the $(4 K_{\exp} U + 4) w_{\min}$ term), per-cell slot bounds ($2 \lfloor \log_2 K_{\mathrm{hub}} \rfloor + 3 \le U$), and global active arity sum bounds hold under the full per-cell energy cap $E_{\mathrm{cell,cap}} := (1 + 5 g)(g + 1) \cdot 700000 D^2 H_{\mathrm{en}}$, together with $\nu \le P$, $2 \le T_0$, and $2 \le \lfloor \log_2 T \rfloor + 1$.
--      - For every $K_c \ge 1$ and $x \ge 2^{2 K_c + 20}$, $K_c (\lfloor \log_2 x \rfloor + 1) \le x / 4$; and for all $r_0, E \in \mathbb{N}$, the strict-partition power cardinality satisfies $|\mathrm{StrictPartPow}(2 r_0, E)| \le 2^{3 \lfloor\sqrt{2 r_0 E}\rfloor + 3}$.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 8 (Zero-clearing Sphere-B seam elimination & `(1 + 5 g)(g + 1)` scaled
parameter/arithmetic bounds):**
Exports the two clean algebraic/numerical upgrades needed by the multi-cell color-round cascade:
- **(8a)** `twoPt_zero_lt` (`e' < g → twoPt e' g 0 ⟨∅, by simp⟩ x b = 0`) and zero-clearing
  Sphere-B seam elimination `seam_elim_B_pure` (restoring `E_B(e_seam) = 0` with ZERO cleared
  non-seam sites and a single `twoPt` fusion at one target `u ∈ activeB.erase e_seam`, obeying
  the weighted potential inequality for all `c_w ≥ 3`).
- **(8b)** Scaled parameter & arithmetic bound package upgrading `local_conc_step7.2.2` to the
  full `(1 + 5 * g) * (g + 1) * 700000 * D^2 * H_en` per-cell energy cap (for `E_B`, `E_frz`,
  and `E_cell`), plus `ν ≤ P`, `2 ≤ T₀`, and `K_c * (Nat.log 2 x + 1) ≤ x / 4`. -/
theorem local_conc_step8 :
    let twoPt := Classical.choose cauchy_cluster_fusion
    -- (8a) `twoPt_zero_lt` + zero-clearing Sphere-B seam elimination
    ((∀ (e' g : ℕ) (x : StrictPart g) (b : StrictPart e'),
        e' < g → twoPt e' g 0 ⟨∅, by simp⟩ x b = 0) ∧
     (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (activeB : Finset (Fin S)) (e_seam o_c : Fin S)
        (_he : e_seam ∈ activeB) (_ho : o_c ∈ activeB) (_hne : e_seam ≠ o_c)
        (R' m_B E'_B : ℕ) (E_B : Fin S → ℕ),
        E_B e_seam = 0 →
        (∀ u : Fin S, u ∉ activeB → E_B u = 0) →
        let E_tot := ∑ u ∈ activeB, E_B u
        ∃ (bValid : Fin S → Fin (E_tot + 3 * m_B + 1) → Bool)
          (bCoeff : Fin S → Fin (E_tot + 3 * m_B + 1) → K),
          (∀ (u : Fin S) (e' : Fin (E_tot + 3 * m_B + 1)), bValid u e' = true →
            let E''_B : Fin S → ℕ := fun w => if w = u then e'.1 else E_B w
            u ∈ activeB.erase e_seam ∧
            E''_B e_seam = 0 ∧
            (∀ w : Fin S, w ∉ activeB → E''_B w = 0) ∧
            (∀ c_w : ℕ, 3 ≤ c_w →
              E''_B o_c + c_w * (∑ w ∈ activeB.erase o_c, E''_B w) ≤
                E_B o_c + c_w * (∑ w ∈ activeB.erase o_c, E_B w) + c_w * m_B)) ∧
          ∀ (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
            (w_B : StrictPartPow (2 * R') m_B),
            (∀ (u : Fin S) (r : Fin R'),
              (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
            (∀ r : Fin R',
              (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
            (∑ F_B : StrictPartPow (2 * R') E'_B,
              if ∀ r : Fin R',
                  (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (∏ sp' : Fin (2 * R'),
                  (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                    (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                    ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                        else ⟨(I_B w).1 sp', by simp [hw]⟩)))
              else 0) =
            ∑ u ∈ activeB.erase e_seam,
              ∑ e' : Fin (E_tot + 3 * m_B + 1),
                if bValid u e' = true then
                  bCoeff u e' *
                  (∑ F_out : StrictPartPow (2 * R') e'.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_out.1 sp', (2 * i + 1))
                          (∑ i ∈ w_B.1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        pfaffianList (cauchyPairEntry ζ)
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                              else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_out.1 sp', by simp [hw]⟩
                              else ⟨(I_B w).1 sp', by simp [hw]⟩)))
                    else 0)
                else 0)) ∧
    -- (8b) `(1 + 5 * g) * (g + 1)` scaled bounds + bit-budget log bound
    ((∀ (p : ℕ) [Fact (Nat.Prime p)] (g ℓ_ar : ℕ), 1 ≤ g → 1 ≤ ℓ_ar →
        let c : ℕ := 2 * (ℓ_ar + 1) + 25
        ∃ (D₀ C : ℕ), 1 ≤ D₀ ∧ 1 ≤ C ∧
          ∀ (D : ℕ), D₀ ≤ D →
            let M_ch : ℕ := D ^ (2 * (ℓ_ar + 1) + 10)
            let U : ℕ := D ^ 4
            let s_cell : ℕ := 1 + 100 * D + g
            let K_exp : ℕ := 1300000 * g * D ^ 2 + 1
            ∃ (e_F : ℕ),
              let F : ℕ := p ^ e_F
              let a_sc : ℕ := F ^ 3
              let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
              let ν : ℕ := s_cell * M_gen
              1 ≤ e_F ∧
              max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F ∧
              1 < ν ∧
              ∀ (b₀ : ℕ), 1 ≤ b₀ →
                ∃ (e_b : ℕ),
                  let b : ℕ := p ^ e_b
                  let e_P : ℕ := e_b - e_F
                  let P : ℕ := p ^ e_P
                  let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
                  let T₀ : ℕ := 2 * a_sc * b * M_ch * D ^ c
                  e_F < e_b ∧ b₀ ≤ b ∧ b = F * P ∧ ν ≤ P ∧ 2 ≤ T₀ ∧
                  (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b ∧
                  ∀ (T W : ℕ), T₀ ≤ T → 1 ≤ W →
                    let R_blk : ℕ := T / (a_sc * b * M_ch)
                    let R' : ℕ := R_blk * M_ch
                    let R : ℕ := R' * b
                    let H_en : ℕ := R * a_sc ^ 2
                    let w_min : ℕ := (T + D ^ c - 1) / D ^ c
                    let E_B_tot_cap : ℕ :=
                      Nat.ceil (2 * (R_blk : ℝ) *
                        (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                        (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) *
                          ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))))
                    let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
                    1 ≤ R_blk ∧ 1 ≤ R' ∧ 1 ≤ R ∧ 1 ≤ w_min ∧
                    2 ≤ Nat.log 2 T + 1 ∧
                    T ≤ 2 * R * a_sc ∧ R * a_sc ≤ T ∧
                    w_min ≤ 2 * T / D ^ c ∧
                    R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ≤ w_min ∧
                    2 * R * (1000 * (g + 1) * D * a_sc) ≤ H_en ∧
                    M_ch * E_B_tot_cap ≤ P * H_en ∧
                    (∀ E_B : ℕ, E_B ≤ P * E_cell_cap →
                      3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min) ∧
                    (∀ (nFrz : ℕ) (E_frz ext_frz w_frz : Fin nFrz → ℕ),
                      nFrz ≤ 2 * (W / (D * T)) →
                      (∀ a, E_frz a ≤ E_cell_cap) →
                      T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
                      (∀ a, ext_frz a ≤ 100 * D * T) →
                      (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
                      (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) +
                        M_ch * (2 * K_exp * U + 4) * w_min) →
                      nFrz ≤ C * W / (D * T) ∧
                      (∀ a, w_frz a ≤ C * D * T) ∧
                      (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
                      (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) ∧
                    (∀ (E_cell : ℕ), E_cell ≤ E_cell_cap →
                      2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                        K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                        g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
                        (4 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar) ∧
                    (2 * w_min ≤ T / D ^ ℓ_ar) ∧
                    (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3 ≤ U) ∧
                    (1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ c) ∧
                    (∀ (sumFrzAr sumSeamR : ℕ),
                      sumFrzAr ≤ C * W →
                      sumSeamR ≤ 11 * W →
                      (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
                        (sumFrzAr + 24 * sumSeamR + 6 * g * (W / (D * T)) * M_ch) +
                      (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
                      (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
                        C * W * (1 + Nat.log 2 D) ^ 2)) ∧
     (∀ (K_c x : ℕ), 1 ≤ K_c → 2 ^ (2 * K_c + 20) ≤ x →
        K_c * (Nat.log 2 x + 1) ≤ x / 4) ∧
     (∀ (r₀ E : ℕ), Fintype.card (StrictPartPow (2 * r₀) E) ≤ 2 ^ (3 * Nat.sqrt (2 * r₀ * E) + 3))) := by
  sorry

end SimpleOmega94
