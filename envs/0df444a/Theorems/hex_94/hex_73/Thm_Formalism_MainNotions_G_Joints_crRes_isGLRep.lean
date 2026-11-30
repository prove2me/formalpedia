-- Prove2me | Theorems.hex_94.hex_73.Thm_Formalism_MainNotions_G_Joints_crRes_isGLRep
-- name    : Formalism.MainNotions.G.Joints.crRes_isGLRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:44:12.540736+00:00
-- url     : https://prove2.me/theorems/94734993-9814-5475-9bc0-b89946a36666
-- title:
--   Joints: cr Res is GLRep
-- statement:
--   The Joints construction uses the cr Res is GLRep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2127-L2150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2127-L2150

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
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.crRes_isGLRep (E : GLOps n K V) (h : GLRel E) (P : Submodule K V) [FiniteDimensional K P] (hP : Stab E P)
    (hPwt : ∀ x ∈ P, ∃ (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → V),
      (∀ mu ∈ T, f mu ∈ weightSp E mu ∧ f mu ∈ P) ∧ x = ∑ mu ∈ T, f mu) :
    IsGLRep (crRes E P hP) := by sorry
