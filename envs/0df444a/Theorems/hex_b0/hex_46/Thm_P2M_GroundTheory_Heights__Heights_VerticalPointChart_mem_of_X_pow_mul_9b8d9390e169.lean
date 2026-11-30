-- Prove2me | Theorems.hex_b0.hex_46.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_X_pow_mul_9b8d9390e169
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_X_pow_mul_9b8d9390e169
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:30:05.593536+00:00
-- url     : https://prove2.me/theorems/b0460e58-cbfa-494f-b414-a42efd509853
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Chart mem of X pow mul 9b8d9390e169: P2 M Ground Theory Heights  Heights Vertical Point Chart mem of X pow mul 9b8d9390e169
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Chart mem of X pow mul 9b8d9390e169 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Chart mem of X pow mul 9b8d9390e169 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L77-L80

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_09.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointChart
variable {T : Type} [Fintype T] {K' : Type} [Field K']
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_X_pow_mul_9b8d9390e169 {W : Ideal (MRing (fun _ : Unit => T))} (hWp : W.IsPrime) {t : T}
    (ht : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ W) {n : ℕ} {f : MRing (fun _ : Unit => T)}
    (h : X ⟨(), t⟩ ^ n * f ∈ W) : f ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointChart».«mem_of_X_pow_mul» := P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_X_pow_mul_9b8d9390e169
