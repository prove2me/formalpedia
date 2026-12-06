-- Prove2me | Theorems.hex_90.hex_03.Thm_UpperTheory_isZFinite_of_centre_span
-- name    : UpperTheory.isZFinite_of_centre_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:31:00.449583+00:00
-- url     : https://prove2.me/theorems/9003b84a-556e-51d7-8bb5-2c154b738b34
-- title:
--   Upper Theory: is ZFinite of centre span
-- statement:
--   The Upper Theory construction uses the is ZFinite of centre span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsZFiniteOfCentreSpan.lean#L13-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsZFiniteOfCentreSpan.lean#L13-L54

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_b8.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsQdetEqPowAddSumCoeffMemSpan
import Definitions.hex_5c.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIdempotentDecompositionMixedSpace
import Definitions.hex_67.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModBotOfMemAdjoinCommuting
import Definitions.hex_89.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalSpanAdjoinOrbitOfCommuting
import Definitions.hex_fb.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QdetGeneratesUniversalEnvelopingCentre
import Definitions.hex_9f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterUActionMemAdjoinCapOp
import Definitions.hex_fe.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsZFiniteOfCentreSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

theorem UpperTheory.isZFinite_of_centre_span :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : archSmooth K n), Centre (Submodule.span ℂ {φ}) → IsZFinite φ := by sorry
