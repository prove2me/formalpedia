-- Prove2me | Theorems.hex_58.hex_74.Thm_GroundTheory_Automorphic_GL2Classical_exists_eq_kGL_of_orthogonal
-- name    : GroundTheory.Automorphic.GL2Classical.exists_eq_kGL_of_orthogonal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:42:54.986544+00:00
-- url     : https://prove2.me/theorems/58744b4f-4184-5d70-9ba2-d4845a986178
-- title:
--   GL2 Classical: exists eq k GL of orthogonal
-- statement:
--   The GL2 Classical construction uses the exists eq k GL of orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/KFinite.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/KFinite.lean#L38-L59

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.exists_eq_kGL_of_orthogonal (K : GL (Fin 2) ℝ)
    (h1 : K 0 0 ^ 2 + K 0 1 ^ 2 = 1) (h2 : K 1 0 ^ 2 + K 1 1 ^ 2 = 1)
    (h3 : K 0 0 * K 1 0 + K 0 1 * K 1 1 = 0) :
    ∃ (w : ℂ) (hw : w ≠ 0), ‖w‖ = 1 ∧ (K = kGL w hw ∨ K = toReal epsilon * kGL w hw) := by sorry
