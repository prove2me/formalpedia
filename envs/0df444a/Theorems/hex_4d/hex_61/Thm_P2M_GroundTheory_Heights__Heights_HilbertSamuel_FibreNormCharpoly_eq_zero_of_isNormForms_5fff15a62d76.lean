-- Prove2me | Theorems.hex_4d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_eq_zero_of_isNormForms_5fff15a62d76
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_eq_zero_of_isNormForms_5fff15a62d76
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:24.064348+00:00
-- url     : https://prove2.me/theorems/4d61b61d-683b-4c8d-bbdf-99c2203a8bc5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Charpoly eq zero of is Norm Forms 5fff15a62d76: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Charpoly eq zero of is Norm
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Charpoly eq zero of is Norm Forms 5fff15a62d76 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Charpoly eq zero of is Norm Forms 5fff15a62d76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L28-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L28-L101

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormCharpoly

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_eq_zero_of_isNormForms_5fff15a62d76 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    [CharZero Ω] {y : (Σ k, ι k) → Ω} {D : ℕ} {L : Fin (D + 1) → MRing ι} {m : ℕ} {s : Ω}
    {c : ℕ → MvPolynomial (Fin (D + 1)) ℚ} (σ : Ω →+* Ω) (μ : Ω) (hμ0 : μ ≠ 0)
    (hL : ∀ j, σ (aeval y (L j)) = μ * aeval y (L j)) (hμ : ∀ d, 0 < d → μ ^ d ≠ 1) (hm : 0 < m)
    (h : IsNormForms y L m s c) : s = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormCharpoly».«eq_zero_of_isNormForms» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormCharpoly_eq_zero_of_isNormForms_5fff15a62d76
