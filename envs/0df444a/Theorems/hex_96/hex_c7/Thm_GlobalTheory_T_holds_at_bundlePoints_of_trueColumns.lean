-- Prove2me | Theorems.hex_96.hex_c7.Thm_GlobalTheory_T_holds_at_bundlePoints_of_trueColumns
-- name    : GlobalTheory.T.holds_at_bundlePoints_of_trueColumns
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:38:57.726884+00:00
-- url     : https://prove2.me/theorems/96c7fbc2-8a1f-54cd-b8f2-4d110565ec75
-- title:
--   T: holds at bundle Points of true Columns
-- statement:
--   The T construction uses the holds at bundle Points of true Columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeliveryAtBundlePointsOfTrueColumnsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeliveryAtBundlePointsOfTrueColumnsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_44.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstructionAtBundlePointsOfTrueColumns
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_fa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeliveryAtBundlePointsOfTrueColumnsStatement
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

theorem GlobalTheory.T.holds_at_bundlePoints_of_trueColumns : ∀ {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd), (∀ K X f T c, Q K X f T c → (positionOf (HasPartAnd fun _ _ _ _ w Z => ∀ a, GlobalTheory.AtG.RowPin w.I w.ok w.l Z a)) K X f T c) → AllBundlePointProperties.ArithmeticConditionAtBundlePoints Q Lk := by sorry
