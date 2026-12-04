-- Prove2me | Theorems.hex_77.hex_c3.Thm_GroundTheory_Automorphic_GL2Classical_isZFinite_liftEquiv_of_mdifferentiable
-- name    : GroundTheory.Automorphic.GL2Classical.isZFinite_liftEquiv_of_mdifferentiable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:53:26.795129+00:00
-- url     : https://prove2.me/theorems/77c38e82-c664-590f-8443-9e9c1e9bf55a
-- title:
--   GL2 Classical: is ZFinite lift Equiv of mdifferentiable
-- statement:
--   The GL2 Classical construction uses the is ZFinite lift Equiv of mdifferentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L314-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L314-L324

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.isZFinite_liftEquiv_of_mdifferentiable (f : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hhol : MDiff (f : ℍ → ℂ)) :
    IsZFinite (⟨(liftEquiv N k f : AdelicGL ℚ 2 → ℂ), (liftEquiv_spec_of_mdifferentiable f hhol).2.1.1⟩ :
      archSmooth ℚ 2) := by sorry
