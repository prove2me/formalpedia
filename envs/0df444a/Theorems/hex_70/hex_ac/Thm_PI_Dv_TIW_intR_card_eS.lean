-- Prove2me | Theorems.hex_70.hex_ac.Thm_PI_Dv_TIW_intR_card_eS
-- name    : PI.Dv.TIW.intR_card_eS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:28:31.976281+00:00
-- url     : https://prove2.me/theorems/70acecd0-5ba4-49c7-baa2-0b492d5c35bb
-- title:
--   TIW: int R card e S
-- statement:
--   The TIW construction uses the int R card e S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TransferIndices/MemOOfIsIntegral.lean#L254-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TransferIndices/MemOOfIsIntegral.lean#L254-L266

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_TauCentralScalar
import Definitions.hex_65.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_GrpNorm
import Definitions.hex_cb.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_DvTransferIdxOf
import Definitions.hex_46.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_MemOOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.TIW
open PI.Dv NumberField
variable {K : Type} [Field K] [NumberField K] {G : Type} [Group G] [Fintype G]

theorem PI.Dv.TIW.intR_card_eS (T : GoodSet K G) (s : T.S) : IntR (((Fintype.card G : ℕ) : K) • eS T s) := by sorry
