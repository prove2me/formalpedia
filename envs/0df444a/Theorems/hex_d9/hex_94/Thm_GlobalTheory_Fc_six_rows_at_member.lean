-- Prove2me | Theorems.hex_d9.hex_94.Thm_GlobalTheory_Fc_six_rows_at_member
-- name    : GlobalTheory.Fc.six_rows_at_member
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T08:28:16.684704+00:00
-- url     : https://prove2.me/theorems/d994984b-6b06-5ae1-b426-302c5edac8f0
-- title:
--   Fc: six rows at member
-- statement:
--   The Fc construction uses the six rows at member property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PeriodEntriesAtBuilt.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PeriodEntriesAtBuilt.lean#L18-L31

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTwistCoresOverTrueColumnsStatement
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeColumnValuationsBundlePointsOverColumnStatement
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferencePeriodIntegralBundlePointsOfOverColumnsStatement
import Definitions.hex_3b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodsIntegralAtBundlePointsStatement
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferenceChainEvaluationBundlePointsOverColumnsAStatement
import Definitions.hex_ef.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainEvaluationRationalIntegralBundlePoinStatement
import Definitions.hex_86.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealSideColumnsCompatibleBundlePointsOverColumnsStatement
import Definitions.hex_80.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodEntriesAtBuilt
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc

theorem GlobalTheory.Fc.six_rows_at_member : ∀ (𝒮 : Slots) (Lk : LkT Bundle),
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.ReferenceChainEvaluationAtBundlePoints S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.TwistedPointAtBundlePoints S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.PeriodAtZeroAtBundlePoints S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.TwistedPeriodAtBundlePoints S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.Row_tie S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => AllBundlePointProperties.LevelPrimeColumnValuationsAtBundlePoints S Lk) := by sorry
