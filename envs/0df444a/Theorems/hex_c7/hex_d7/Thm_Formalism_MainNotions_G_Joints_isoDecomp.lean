-- Prove2me | Theorems.hex_c7.hex_d7.Thm_Formalism_MainNotions_G_Joints_isoDecomp
-- name    : Formalism.MainNotions.G.Joints.isoDecomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:23:04.734078+00:00
-- url     : https://prove2.me/theorems/c7d74dd7-2694-51bd-b4b9-cc0ea00862a6
-- title:
--   Joints: iso Decomp
-- statement:
--   The Joints construction uses the iso Decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2601-L2603
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2601-L2603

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
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.Joints.isoDecomp (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (hE : IsGLRep E) :
    ∃ e : (Fin n → ℤ) → Module.End K V, DecSys (isoSub E) e := by sorry
