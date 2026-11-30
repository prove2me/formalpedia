-- Prove2me | Theorems.hex_cb.hex_e7.Thm_Formalism_L2_SG_Pf_mapBlocks_append
-- name    : Formalism.L2.SG.Pf.mapBlocks_append
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:28:30.849137+00:00
-- url     : https://prove2.me/theorems/cbe71695-7dd2-5b2b-a58f-710225d2a7f7
-- title:
--   Pf: map Blocks append
-- statement:
--   The Pf construction uses the map Blocks append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L151-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L151-L155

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

theorem Formalism.L2.SG.Pf.mapBlocks_append {A B : Type} (f : ℕ → ℕ → A → B) : ∀ (l0 l1 : List (A × ℕ)) (a : ℕ),
    mapBlocks f a (l0 ++ l1) = mapBlocks f a l0 ++ mapBlocks f (a + (l0.map Prod.snd).sum) l1
  := by sorry
