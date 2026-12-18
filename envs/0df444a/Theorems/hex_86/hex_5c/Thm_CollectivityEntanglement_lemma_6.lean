-- Prove2me | Theorems.hex_86.hex_5c.Thm_CollectivityEntanglement_lemma_6
-- name    : CollectivityEntanglement.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:11:17.589569+00:00
-- url     : https://prove2.me/theorems/865c5771-d729-5ec5-81a7-e09363233ba9
-- title:
--   Lemma 6 — compression to a retained space preserves the gap and the ground state
-- statement:
--   Let P be an orthogonal projection of rank ≥ 2 and V a coisometry with V†V = P, VV† = 1. Define ε_P := ‖(1−P)|Ω⟩‖^2 < 1, ε_E := ⟨Ω|(1−P)(H−E0)(1−P)|Ω⟩, e_P := ε_E/(1−ε_P). For H_P := VHV†: E0(H_P) ≤ E0 + e_P and E1(H_P) ≥ E0 + ∆. If e_P < ∆, H_P has a unique ground state, gap ≥ ∆ − e_P, and its normalized ground state can be phased so that ‖V†|Ω_P⟩ − |Ω⟩‖ ≤ √(2e_P/∆).
--
--   Differences from the source:
--   - encoding: E₀(H_P), E₁(H_P); "H_P has a unique ground state, its gap is at least ∆ − e_P, and its normalized ground state can be phased so that …" → lowest two eigenvalues with multiplicity; ∃ unit Ω_P with IsGappedGroundState H_P Ω_P E₀(H_P) (∆ − e_P) and ‖V†Ω_P − Ω‖ ≤ (2e_P/∆)^{1/2}; reason: same content; the phase choice is the existential
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 6, p. 17 (PDF 32)

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 6 (Supplementary p. 17, PDF 32). Let `P` be an orthogonal projection of rank at least two
and `V` a coisometry with `V†V = P`, `VV† = 1`. With `ε_P := ‖(1−P)|Ω⟩‖² < 1`,
`ε_E := ⟨Ω|(1−P)(H−E₀)(1−P)|Ω⟩`, `e_P := ε_E/(1−ε_P)` and `H_P := VHV†`: `E₀(H_P) ≤ E₀ + e_P` and
`E₁(H_P) ≥ E₀ + ∆`. If `e_P < ∆`, then `H_P` has a unique ground state, its gap is at least
`∆ − e_P`, and its normalized ground state can be phased so that `‖V†|Ω_P⟩ − |Ω⟩‖ ≤ (2e_P/∆)^{1/2}`. -/
theorem lemma_6 {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (H : Matrix κ κ ℂ) (hH : H.IsHermitian) (Ω : κ → ℂ) (E Δ : ℝ) (hΔ : 0 < Δ)
    (hΩ : IsGappedGroundState H Ω E Δ) (P : Matrix κ κ ℂ) (hP : IsOrthProj P) (hrank : 2 ≤ P.rank)
    (V : Matrix τ κ ℂ) (hV : IsCoisometryOnto V P)
    (hεP : vnorm ((1 - P) *ᵥ Ω) ^ 2 < 1) :
    let εP := vnorm ((1 - P) *ᵥ Ω) ^ 2
    let εE := (expect ((1 - P) * (H - (E : ℂ) • 1) * (1 - P)) Ω).re
    let eP := εE / (1 - εP)
    let HP := V * H * Vᴴ
    E0 HP ≤ E + eP ∧ E + Δ ≤ E1 HP ∧
      (eP < Δ → ∃ ΩP : τ → ℂ, IsGappedGroundState HP ΩP (E0 HP) (Δ - eP) ∧
        vnorm (Vᴴ *ᵥ ΩP - Ω) ≤ Real.sqrt (2 * eP / Δ)) := by sorry

end CollectivityEntanglement
