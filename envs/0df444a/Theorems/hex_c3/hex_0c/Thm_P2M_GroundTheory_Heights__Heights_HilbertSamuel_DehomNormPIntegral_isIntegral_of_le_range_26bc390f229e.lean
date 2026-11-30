-- Prove2me | Theorems.hex_c3.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_isIntegral_of_le_range_26bc390f229e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_isIntegral_of_le_range_26bc390f229e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:23.063503+00:00
-- url     : https://prove2.me/theorems/c30cf381-2612-54ea-93e6-2024c4424dd4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral is Integral of le range 26bc390f229e: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral is Integral of le
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral is Integral of le range 26bc390f229e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral is Integral of le range 26bc390f229e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L39-L50

import Mathlib
import Definitions.hex_30.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomNormPIntegral
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomNormPIntegral

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_isIntegral_of_le_range_26bc390f229e {R Ω : Type*} [CommRing R] [CommRing Ω] [Algebra R Ω] (B : Subalgebra ℤ Ω)
    (hB : ∀ b ∈ B, ∃ r, algebraMap R Ω r = b) {x : Ω} (hx : IsIntegral B x) : IsIntegral R x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomNormPIntegral».«isIntegral_of_le_range» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_isIntegral_of_le_range_26bc390f229e
