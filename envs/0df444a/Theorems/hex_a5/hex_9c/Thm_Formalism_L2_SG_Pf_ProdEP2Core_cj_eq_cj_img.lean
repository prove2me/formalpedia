-- Prove2me | Theorems.hex_a5.hex_9c.Thm_Formalism_L2_SG_Pf_ProdEP2Core_cj_eq_cj_img
-- name    : Formalism.L2.SG.Pf.ProdEP2Core.cj_eq_cj_img
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:22:23.454398+00:00
-- url     : https://prove2.me/theorems/a59c7003-a61a-59b8-92e5-48b92163af90
-- title:
--   Prod EP2 Core: cj eq cj img
-- statement:
--   The Prod EP2 Core construction uses the cj eq cj img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioRetr.lean#L38-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioRetr.lean#L38-L61

import Mathlib
import Definitions.hex_b5.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjSub
import Definitions.hex_a7.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioRetr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Core
open Formalism.L2.SG.Pf.IndexCocycleOrbits
variable {G : Type} [Group G]

theorem Formalism.L2.SG.Pf.ProdEP2Core.cj_eq_cj_img {S N : Subgroup G} {π : G → G} (h : Retr S N π) {H : Subgroup G} (hH : H ≤ N) {g₀ : G}
    (hg : g₀ ∈ N) (hC : cj g₀ H ≤ S) : cj g₀ H = cj (π g₀) (img h H hH) := by sorry
