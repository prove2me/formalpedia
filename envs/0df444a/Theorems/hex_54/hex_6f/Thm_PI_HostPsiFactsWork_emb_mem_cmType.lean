-- Prove2me | Theorems.hex_54.hex_6f.Thm_PI_HostPsiFactsWork_emb_mem_cmType
-- name    : PI.HostPsiFactsWork.emb_mem_cmType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:09:46.935329+00:00
-- url     : https://prove2.me/theorems/546f2b1f-e61c-51c3-a3d3-6ad8e16f365b
-- title:
--   Host Psi Facts Work: emb mem cm Type
-- statement:
--   The Host Psi Facts Work construction uses the emb mem cm Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/EmbMemCmType.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/EmbMemCmType.lean#L17-L23

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType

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

theorem PI.HostPsiFactsWork.emb_mem_cmType (H : Host R) (g : R.GG) (hg : g ∈ R.Psi) :
    H.emb g ∈ H.cmType := by sorry
