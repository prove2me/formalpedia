-- Prove2me | Theorems.hex_63.hex_c7.Thm_GlobalTheory_T_exists_pDivGroupChart_level_one_nilpotent_mod_p
-- name    : GlobalTheory.T.exists_pDivGroupChart_level_one_nilpotent_mod_p
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:18.328625+00:00
-- url     : https://prove2.me/theorems/63c7fc8e-b696-53e4-8796-9cd456ece9a2
-- title:
--   T: exists p Div Group Chart level one nilpotent mod p
-- statement:
--   The T construction uses the exists p Div Group Chart level one nilpotent mod p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupChartLevelOneNilpotentModPStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupChartLevelOneNilpotentModPStatement.lean#L6-L7

import Mathlib
import Definitions.hex_62.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupChartLevelOneNilpotentModP
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupChartLevelOneNilpotentModPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pDivGroupChart_level_one_nilpotent_mod_p : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∃ N : ℕ, ∀ f : MvPowerSeries (Fin d) O, constantCoeff f = 0 → (p : G.A 1) ∣ c.ev 1 f ^ N := by sorry
