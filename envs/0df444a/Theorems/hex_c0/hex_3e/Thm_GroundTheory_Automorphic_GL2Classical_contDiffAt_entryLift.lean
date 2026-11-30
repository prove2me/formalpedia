-- Prove2me | Theorems.hex_c0.hex_3e.Thm_GroundTheory_Automorphic_GL2Classical_contDiffAt_entryLift
-- name    : GroundTheory.Automorphic.GL2Classical.contDiffAt_entryLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:56:10.941832+00:00
-- url     : https://prove2.me/theorems/c03e13a8-8d95-4e7a-81cd-c1ccbc57d338
-- title:
--   GL2 Classical: cont Diff At entry Lift
-- statement:
--   The GL2 Classical construction uses the cont Diff At entry Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Smooth.lean#L67-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Smooth.lean#L67-L116

import Mathlib
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global

theorem GroundTheory.Automorphic.GL2Classical.contDiffAt_entryLift (k : ℤ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    {m : Fin 2 → Fin 2 → ℝ} (hm : 0 < m 0 0 * m 1 1 - m 0 1 * m 1 0) :
    ContDiffAt ℝ ∞ (entryLift k F) m := by sorry
