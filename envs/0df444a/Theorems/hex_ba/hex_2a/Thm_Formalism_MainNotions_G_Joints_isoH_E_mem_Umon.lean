-- Prove2me | Theorems.hex_ba.hex_2a.Thm_Formalism_MainNotions_G_Joints_isoH_E_mem_Umon
-- name    : Formalism.MainNotions.G.Joints.isoH_E_mem_Umon
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:08.181499+00:00
-- url     : https://prove2.me/theorems/ba2a9a0a-fa27-55c1-8ef8-9d78ba7f08b9
-- title:
--   Joints: iso H E mem Umon
-- statement:
--   The Joints construction uses the iso H E mem Umon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1907-L1908
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1907-L1908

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

theorem Formalism.MainNotions.G.Joints.isoH_E_mem_Umon (E : GLOps n K V) (a b : Fin n) : E a b ∈ Umon E := by sorry
