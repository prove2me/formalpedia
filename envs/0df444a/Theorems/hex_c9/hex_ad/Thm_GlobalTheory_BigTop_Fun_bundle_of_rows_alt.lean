-- Prove2me | Theorems.hex_c9.hex_ad.Thm_GlobalTheory_BigTop_Fun_bundle_of_rows_alt
-- name    : GlobalTheory.BigTop.Fun.bundle_of_rows_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:50:36.773338+00:00
-- url     : https://prove2.me/theorems/c9adfa5d-fa9b-5915-bc4a-5e06ad926fca
-- title:
--   Fun: bundle of rows alt
-- statement:
--   The Fun construction uses the bundle of rows alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BundleOfRows.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BundleOfRows.lean#L13-L17

import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleOfRows
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_e0.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LeafInfinitePlaceBound
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_0c.hex_b8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BundleOfRows
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.BigTop.Fun.bundle_of_rows_alt : _root_.GlobalTheory.BigTop.Fun.BundleCondition := by sorry
