-- Prove2me | Theorems.hex_4a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_finiteDimensional_valueSpan_95c147ade6fd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_finiteDimensional_valueSpan_95c147ade6fd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:16:40.129591+00:00
-- url     : https://prove2.me/theorems/4a416c57-c433-50aa-b56d-1b99c9455a07
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert finite Dimensional value Span 95c147ade6fd: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert fini
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert finite Dimensional value Span 95c147ade6fd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert finite Dimensional value Span 95c147ade6fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHeightsirationalHilb.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHeightsirationalHilb.lean#L76-L83

import Mathlib
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_a9.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHeightsirationalHilb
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockBirationalHilbert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_finiteDimensional_valueSpan_95c147ade6fd (y : (Σ k, ι k) → Ω) (a : K → ℕ) :
    FiniteDimensional ℚ (valueSpan y a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockBirationalHilbert».«finiteDimensional_valueSpan» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_finiteDimensional_valueSpan_95c147ade6fd
