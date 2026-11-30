-- Prove2me | Theorems.hex_5e.hex_dd.Thm_PI_AmpRootJacW_blk_lt
-- name    : PI.AmpRootJacW.blk_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:02.188978+00:00
-- url     : https://prove2.me/theorems/5edd8497-46fa-5598-bc1d-38d1e825653a
-- title:
--   Amp Root Jac W: blk lt
-- statement:
--   The Amp Root Jac W construction uses the blk lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/BlkLt.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/BlkLt.lean#L9-L22

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AmpRootJacW
open Formalism.MainNotions.S PI.AmpRootCommon

theorem PI.AmpRootJacW.blk_lt : ∀ (bs : List (ℂ × ℕ)) (i j : ℕ), i < j → j < (bs.map Prod.snd).sum →
    blockIdx bs i ≠ blockIdx bs j → pv bs i < pv bs j
  := by sorry
