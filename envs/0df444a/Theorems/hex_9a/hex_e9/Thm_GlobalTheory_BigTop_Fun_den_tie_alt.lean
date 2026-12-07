-- Prove2me | Theorems.hex_9a.hex_e9.Thm_GlobalTheory_BigTop_Fun_den_tie_alt
-- name    : GlobalTheory.BigTop.Fun.den_tie_alt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:04:15.150569+00:00
-- url     : https://prove2.me/theorems/9ae9756b-5d39-50df-a6af-d5059eac9df0
-- title:
--   Fun: den tie alt
-- statement:
--   The Fun construction uses the den tie alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/DenTie.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/DenTie.lean#L14-L26

import Definitions.hex_5f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenominatorFittedIdentity
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_45.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SettingAtPoint
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_e0.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LeafInfinitePlaceBound
import Definitions.hex_f6.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GBigAtTiedStatement
import Definitions.hex_39.hex_a0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DenTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun

theorem GlobalTheory.BigTop.Fun.den_tie_alt : _root_.GlobalTheory.BigTop.Fun.SettingAtPoint → (Closed FamHyp fun Fm _ => _root_.GlobalTheory.BigTop.EventuallyAtPoints Fm fun x _ i _ => |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) →
    DenSum → _root_.GlobalTheory.BigTop.Fun.LeafDensity @Comparison₂ := by sorry
