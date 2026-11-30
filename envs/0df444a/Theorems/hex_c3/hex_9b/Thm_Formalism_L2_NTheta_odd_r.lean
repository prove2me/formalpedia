-- Prove2me | Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r
-- name    : Formalism.L2.NTheta.odd_r
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:07.097766+00:00
-- url     : https://prove2.me/theorems/c39bab97-e207-5788-8342-793e0a6cdb12
-- title:
--   NTheta: odd r
-- statement:
--   The NTheta construction uses the odd r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L147-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean#L147-L153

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

theorem Formalism.L2.NTheta.odd_r (R : Ranks) : Odd R.r := by sorry
