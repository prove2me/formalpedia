-- Prove2me | Theorems.hex_cc.hex_b8.Thm_CollectivityEntanglement_lemma_7
-- name    : CollectivityEntanglement.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:58.649483+00:00
-- url     : https://prove2.me/theorems/ccb8946c-7dcb-5212-abde-1d1e123fefe4
-- title:
--   Lemma 7 — finite-interval small-hopping tail bound
-- statement:
--   Let K = K† be finite-dimensional with a unique normalized ground state |ω⟩ and gap δ > 0. Let {R_x}_{x=0}^N be orthogonal projections summing to 1 with R_yKR_x = 0 for |y−x| > 2; R_{≤x}, R_{>x}; m* the smallest integer with ‖R_{≤m*}|ω⟩‖^2 ≥ 1/2. For an integer z > m* let j(x) := Σ_{a=1}^2 ‖R_{x+a}KR_x‖, J[m*,z] := max_{m*≤x≤z} j(x), ρ := J[m*,z]/δ (out-of-range shells zero). If 0 < ρ < 1 then ‖R_{>z}|ω⟩‖ ≤ (8ρ^2/(1+8ρ^2))^{(1/2)⌈(z−m*)/2⌉} ≤ ρ^{(z−m*)/8}. If J[m*,z] = 0 the left-hand side vanishes.
--
--   Differences from the source:
--   - encoding: shells {R_x}_{x=0}^N, out-of-range shells zero, m_* the smallest integer with ‖R_{≤m_*}|ω⟩‖² ≥ 1/2, J[m_*,z] the maximum over m_* ≤ x ≤ z → R : ℕ → matrices, orthogonal projections for x ≤ N, zero for x > N, summing to 1; m_* characterized by its minimality; J as a finite maximum (sup′); exponent ½⌈(z−m_*)/2⌉ as a real power; reason: same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 7, p. 19 (PDF 34)

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 7 (Supplementary p. 19, PDF 34). Let `K = K†` be finite-dimensional with unique normalized
ground state `|ω⟩` and gap `δ > 0`; let `{R_x}_{x=0}^N` be orthogonal projections summing to `1` with
`R_yKR_x = 0` for `|y − x| > 2` (out-of-range shells are zero); `R_{≤x} := Σ_{y≤x} R_y`,
`R_{>x} := Σ_{y>x} R_y`; `m_*` the smallest integer with `‖R_{≤m_*}|ω⟩‖² ≥ 1/2`. For an integer
`z > m_*`, `j(x) := Σ_{a=1}^{2} ‖R_{x+a}KR_x‖`, `J[m_*,z] := max_{m_*≤x≤z} j(x)`, `ρ := J[m_*,z]/δ`.
If `0 < ρ < 1` then `‖R_{>z}|ω⟩‖ ≤ (8ρ²/(1+8ρ²))^{⌈(z−m_*)/2⌉/2} ≤ ρ^{(z−m_*)/8}`; if `J[m_*,z] = 0`
then `R_{>z}|ω⟩ = 0`. -/
theorem lemma_7 {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℂ) (hK : K.IsHermitian)
    (ω : κ → ℂ) (E δ : ℝ) (hδ : 0 < δ) (hω : IsGappedGroundState K ω E δ) (N : ℕ)
    (R : ℕ → Matrix κ κ ℂ) (hRproj : ∀ x, x ≤ N → IsOrthProj (R x)) (hRzero : ∀ x, N < x → R x = 0)
    (hRsum : ∑ x ∈ Finset.range (N + 1), R x = 1)
    (hband : ∀ x y : ℕ, 2 < Int.natAbs ((y : ℤ) - x) → R y * K * R x = 0)
    (mstar : ℕ)
    (hm1 : 1 / 2 ≤ vnorm ((∑ y ∈ Finset.range (mstar + 1), R y) *ᵥ ω) ^ 2)
    (hm2 : ∀ m, m < mstar → vnorm ((∑ y ∈ Finset.range (m + 1), R y) *ᵥ ω) ^ 2 < 1 / 2)
    (z : ℕ) (hz : mstar < z) :
    let j : ℕ → ℝ := fun x => opNorm (R (x + 1) * K * R x) + opNorm (R (x + 2) * K * R x)
    let Jmax : ℝ := (Finset.Icc mstar z).sup' (Finset.nonempty_Icc.mpr hz.le) j
    let ρ : ℝ := Jmax / δ
    let tail : ℝ := vnorm ((∑ y ∈ Finset.Ioc z N, R y) *ᵥ ω)
    ((0 < ρ ∧ ρ < 1) →
      tail ≤ (8 * ρ ^ 2 / (1 + 8 * ρ ^ 2)) ^ ((1 / 2 : ℝ) * (⌈((z - mstar : ℕ) : ℝ) / 2⌉ : ℝ)) ∧
      (8 * ρ ^ 2 / (1 + 8 * ρ ^ 2)) ^ ((1 / 2 : ℝ) * (⌈((z - mstar : ℕ) : ℝ) / 2⌉ : ℝ)) ≤
        ρ ^ (((z - mstar : ℕ) : ℝ) / 8)) ∧
    (Jmax = 0 → (∑ y ∈ Finset.Ioc z N, R y) *ᵥ ω = 0) := by sorry

end CollectivityEntanglement
