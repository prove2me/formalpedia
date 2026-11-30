-- Prove2me | Theorems.hex_cd.hex_c5.Thm_Formalism_L2_SG_LsDatumB_hasSum_of_fiber
-- name    : Formalism.L2.SG.LsDatumB.hasSum_of_fiber
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:39:10.967328+00:00
-- url     : https://prove2.me/theorems/cdc58198-f96a-4e61-b2c7-08a2f03a4555
-- title:
--   Ls Datum B: has Sum of fiber
-- statement:
--   The Ls Datum B construction uses the has Sum of fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumB.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumB.lean#L12-L23

import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_44.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumB
open scoped BigOperators
open Classical

theorem Formalism.L2.SG.LsDatumB.hasSum_of_fiber {P G : Type*} [Finite P] (c : P → ℂ) (cls : P → G) (F : G → ℂ)
    (hF : ∀ g, HasSum (fun x : {x : P // cls x = g} => c x.1) (F g)) {s : ℂ} (hs : HasSum F s) :
    HasSum c s := by sorry
