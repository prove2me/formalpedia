-- Prove2me | Theorems.hex_9d.hex_a9.Thm_Formalism_L2_NTheta_lamAt_add_add_le
-- name    : Formalism.L2.NTheta.lamAt_add_add_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:07.850602+00:00
-- url     : https://prove2.me/theorems/9da977a4-1bfc-5e74-94f6-eab6db5a62b3
-- title:
--   NTheta: lam At add add le
-- statement:
--   The NTheta construction uses the lam At add add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L98-L105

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

theorem Formalism.L2.NTheta.lamAt_add_add_le {R : Ranks} (h : HCParam R) : ∀ d n : ℕ, n + d < R.r → lamAt h (n + d) + d ≤ lamAt h n
  := by sorry
