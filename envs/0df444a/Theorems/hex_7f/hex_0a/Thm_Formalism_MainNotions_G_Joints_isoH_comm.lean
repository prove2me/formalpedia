-- Prove2me | Theorems.hex_7f.hex_0a.Thm_Formalism_MainNotions_G_Joints_isoH_comm
-- name    : Formalism.MainNotions.G.Joints.isoH_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:40.281223+00:00
-- url     : https://prove2.me/theorems/7f0a6487-fb5b-54bf-844a-1f261d1d7d61
-- title:
--   Joints: iso H comm
-- statement:
--   The Joints construction uses the iso H comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1977-L1983
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1977-L1983

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.isoH_comm (E : GLOps n K V) (h : GLRel E) (a b c d : Fin n) (x : V) :
    E a b (E c d x) = E c d (E a b x) +
      ((if b = c then E a d else 0 : Module.End K V) x - (if d = a then E c b else 0 : Module.End K V) x) := by sorry
