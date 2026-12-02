-- Prove2me | Theorems.hex_a5.hex_dd.Thm_PI_HostPsiFactsWork_host_sqd_ne_zero
-- name    : PI.HostPsiFactsWork.host_sqd_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:33:26.028819+00:00
-- url     : https://prove2.me/theorems/a5dd4240-ba35-413f-bdfb-16aa8fb2e950
-- title:
--   Host Psi Facts Work: host sqd ne zero
-- statement:
--   The Host Psi Facts Work construction uses the host sqd ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L14-L21

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits
open PI PI.HostPsiFactsWork
variable {R : Ranks}

theorem PI.HostPsiFactsWork.host_sqd_ne_zero (H : Host R) : H.sqd ≠ 0 := by sorry
