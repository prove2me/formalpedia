-- Prove2me | Theorems.hex_84.hex_a6.Thm_P2M_PositivityTheory_LocInh_fund__CD_qB_9533eb1de63a
-- name    : P2M_PositivityTheory_LocInh_fund__CD_qB_9533eb1de63a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:14.364478+00:00
-- url     : https://prove2.me/theorems/84a687cb-f8a1-5ad7-870b-8f36389c5290
-- title:
--   P2 M Positivity Theory Loc Inh fund  CD q B 9533eb1de63a: P2 M Positivity Theory Loc Inh fund  CD q B 9533eb1de63a
-- statement:
--   The P2 M Positivity Theory Loc Inh fund  CD q B 9533eb1de63a construction uses the P2 M Positivity Theory Loc Inh fund  CD q B 9533eb1de63a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L77-L80

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh_fund__CD_qB_9533eb1de63a (q : ℚ_[l]) : ιCD l (qB l q) =
    algebraMap (Per6.BdRp l) (Per6.BdR l) (algebraMap ℚ_[l] (Per6.BdRp l) q) := by sorry

alias «PositivityTheory».«LocInh».«fund_ιCD_qB» := P2M_PositivityTheory_LocInh_fund__CD_qB_9533eb1de63a
