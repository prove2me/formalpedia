-- Prove2me | Theorems.hex_5e.hex_e9.Thm_PI_HostPsiFactsWork_mk_conj_comp
-- name    : PI.HostPsiFactsWork.mk_conj_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:02:28.210824+00:00
-- url     : https://prove2.me/theorems/5ee938db-85b1-5dad-8558-c2a75dfabd17
-- title:
--   Host Psi Facts Work: mk conj comp
-- statement:
--   The Host Psi Facts Work construction uses the mk conj comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L73-L77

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

theorem PI.HostPsiFactsWork.mk_conj_comp (H : Host R) (φ : H.E →+* ℂ) :
    InfinitePlace.mk ((starRingEnd ℂ).comp φ) = InfinitePlace.mk φ := by sorry
