-- Prove2me | Theorems.hex_cf.hex_0c.Thm_PositivityTheory_LocInh_fund_core
-- name    : PositivityTheory.LocInh.fund_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:08.648488+00:00
-- url     : https://prove2.me/theorems/cf0ce680-fcff-543f-b2dd-92ec25c88409
-- title:
--   Loc Inh: fund core
-- statement:
--   The Loc Inh construction uses the fund core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean#L65-L75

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

theorem PositivityTheory.LocInh.fund_core {y : ACris.ACris ℂ_[l] l} {m n : ℕ} {z : Per6.BdRp l}
    (hy : ACris.phi ℂ_[l] l y = (l : ACris.ACris ℂ_[l] l) ^ n * y)
    (hz : ACris.iota ℂ_[l] l y = ACris.iota ℂ_[l] l (l : ACris.ACris ℂ_[l] l) ^ m *
      ACris.iota ℂ_[l] l (Per6.tA l) ^ n * z) :
    ∃ q : ℚ_[l], z = algebraMap ℚ_[l] (Per6.BdRp l) q := by sorry
