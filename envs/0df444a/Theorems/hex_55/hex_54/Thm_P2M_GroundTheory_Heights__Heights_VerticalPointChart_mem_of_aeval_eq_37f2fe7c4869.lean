-- Prove2me | Theorems.hex_55.hex_54.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_aeval_eq_37f2fe7c4869
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_aeval_eq_37f2fe7c4869
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:24:47.041817+00:00
-- url     : https://prove2.me/theorems/555407b1-5952-4b5e-97a3-53f51fde295f
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Chart mem of aeval eq 37f2fe7c4869: P2 M Ground Theory Heights  Heights Vertical Point Chart mem of aeval eq 37f2fe7c4869
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Chart mem of aeval eq 37f2fe7c4869 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Chart mem of aeval eq 37f2fe7c4869 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L64-L73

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

theorem P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_aeval_eq_37f2fe7c4869 (y : (Σ _ : Unit, T) → K') {W : Ideal (MRing (fun _ : Unit => T))}
    (hPW : mCoordIdeal y ≤ W) {f g : MRing (fun _ : Unit => T)} {n n' : ℕ}
    (hf : IsMultiHomog f (fun _ => n)) (hg : IsMultiHomog g (fun _ => n')) (hnn : n = n')
    (he : aeval y f = aeval y g) (hfW : f ∈ W) : g ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointChart».«mem_of_aeval_eq» := P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_aeval_eq_37f2fe7c4869
