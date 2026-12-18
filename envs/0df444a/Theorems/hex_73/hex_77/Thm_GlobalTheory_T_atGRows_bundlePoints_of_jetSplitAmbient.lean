-- Prove2me | Theorems.hex_73.hex_77.Thm_GlobalTheory_T_atGRows_bundlePoints_of_jetSplitAmbient
-- name    : GlobalTheory.T.atGRows_bundlePoints_of_jetSplitAmbient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:52:32.619472+00:00
-- url     : https://prove2.me/theorems/7377766a-c817-56f4-b5fa-d11a778f92e7
-- title:
--   T: at GRows bundle Points of jet Split Ambient
-- statement:
--   The T construction uses the at GRows bundle Points of jet Split Ambient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodValuationsTypePrimesOfJetTableSplitPrimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodValuationsTypePrimesOfJetTableSplitPrimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodValuationsTypePrimesOfJetTableSplitPrime
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_48.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodValuationsTypePrimesOfJetTableSplitPrimeStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.atGRows_bundlePoints_of_jetSplitAmbient : GlobalTheory.AtG.JetSplitAmb → ∀ {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd), (∀ K X f T c, Q K X f T c → (positionOf (HasPartAnd fun _ _ _ _ w Z => ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a)) K X f T c) → AllBundlePointProperties.ArithmeticConditionAtBundlePoints Q Lk := by sorry
