-- Prove2me | Theorems.hex_6b.hex_2e.Thm_P2M_GroundTheory_Automorphic_GL2Classical_uAction___adelicLift_2ed9603c32ca
-- name    : P2M_GroundTheory_Automorphic_GL2Classical_uAction___adelicLift_2ed9603c32ca
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:36.955713+00:00
-- url     : https://prove2.me/theorems/6b2e04ea-bd9c-5e5e-8ea5-a82078410a01
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical u Action   adelic Lift 2ed9603c32ca: P2 M Ground Theory Automorphic GL2 Classical u Action   adelic Lift 2ed9603c32ca
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical u Action   adelic Lift 2ed9603c32ca construction uses the P2 M Ground Theory Automorphic GL2 Classical u Action   adelic Lift 2ed9603c32ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L136-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L136-L189

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_8d.hex_b7.Thm_GroundTheory_Automorphic_GL2Classical_isArchSmooth_adelicLift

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

theorem P2M_GroundTheory_Automorphic_GL2Classical_uAction___adelicLift_2ed9603c32ca {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (hhol : MDiff f)
    (X : (isExpLieAlgebra ℚ 2).lieSubalgebra) (g : AdelicGL ℚ 2) :
    (uAction (UniversalEnvelopingAlgebra.ι ℝ X) ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ :
        AdelicGL ℚ 2 → ℂ) g =
      gl2WeightChar k ((lieRealMat X).map (↑)) * adelicLift N k f g +
        gl2HolCoeff ((lieRealMat X).map (↑)) * entryLiftKappa k (f ∘ ofComplex) (decompGL N g) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«uAction_ι_adelicLift» := P2M_GroundTheory_Automorphic_GL2Classical_uAction___adelicLift_2ed9603c32ca
