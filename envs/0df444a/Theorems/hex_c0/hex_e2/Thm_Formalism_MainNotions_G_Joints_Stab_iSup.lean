-- Prove2me | Theorems.hex_c0.hex_e2.Thm_Formalism_MainNotions_G_Joints_Stab_iSup
-- name    : Formalism.MainNotions.G.Joints.Stab_iSup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:43.593114+00:00
-- url     : https://prove2.me/theorems/c0e2e337-60d9-5103-aed4-f35a8204fa5b
-- title:
--   Joints: Stab i Sup
-- statement:
--   The Joints construction uses the Stab i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2403-L2407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2403-L2407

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.Joints.Stab_iSup {J : Sort*} (f : J → Submodule K V) (h : ∀ i, Stab E (f i)) : Stab E (⨆ i, f i) := by sorry
