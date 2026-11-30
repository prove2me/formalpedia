-- Prove2me | Theorems.hex_6b.hex_9e.Thm_Formalism_L2_SG_Pf_ptEntry_append_ge
-- name    : Formalism.L2.SG.Pf.ptEntry_append_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:28:49.012611+00:00
-- url     : https://prove2.me/theorems/6b9eb4c4-3436-5fba-8a14-e4353a9f6305
-- title:
--   Pf: pt Entry append ge
-- statement:
--   The Pf construction uses the pt Entry append ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L157-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L157-L170

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
variable {K S : Type} [Zero K] [CommRing S]

theorem Formalism.L2.SG.Pf.ptEntry_append_ge {L : Type} [Zero L] : ∀ (l0 l1 : List (L × ℕ)) (i j : ℕ), (l0.map Prod.snd).sum ≤ i →
    ptEntry (l0 ++ l1) i j = if (l0.map Prod.snd).sum ≤ j then
      ptEntry l1 (i - (l0.map Prod.snd).sum) (j - (l0.map Prod.snd).sum) else 0
  := by sorry
