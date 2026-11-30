-- Prove2me | Theorems.hex_bf.hex_fc.Thm_Formalism_L2_NTheta_lamAt_step
-- name    : Formalism.L2.NTheta.lamAt_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:11.899996+00:00
-- url     : https://prove2.me/theorems/bffcb723-d0a3-5bfc-8a74-d9e15b794662
-- title:
--   NTheta: lam At step
-- statement:
--   The NTheta construction uses the lam At step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L89-L96

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.NTheta.lamAt_step {R : Ranks} (h : HCParam R) (n : ℕ) (hn : n + 1 < R.r) : lamAt h (n + 1) + 1 ≤ lamAt h n := by sorry
