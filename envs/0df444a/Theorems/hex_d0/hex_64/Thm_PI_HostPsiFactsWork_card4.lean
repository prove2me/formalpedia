-- Prove2me | Theorems.hex_d0.hex_64.Thm_PI_HostPsiFactsWork_card4
-- name    : PI.HostPsiFactsWork.card4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:43:42.171608+00:00
-- url     : https://prove2.me/theorems/d064b7ed-353f-5f4c-a8ad-fd24768f6a0f
-- title:
--   Host Psi Facts Work: card4
-- statement:
--   The Host Psi Facts Work construction uses the card4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/EmbMemCmType.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/EmbMemCmType.lean#L25-L30

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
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

theorem PI.HostPsiFactsWork.card4 : PI.EtaHostFacts.Card4 := by sorry
