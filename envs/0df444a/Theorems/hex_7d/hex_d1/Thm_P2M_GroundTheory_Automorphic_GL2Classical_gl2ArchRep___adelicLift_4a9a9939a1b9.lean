-- Prove2me | Theorems.hex_7d.hex_d1.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_4a9a9939a1b9
-- name    : P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_4a9a9939a1b9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:29.846914+00:00
-- url     : https://prove2.me/theorems/7dd148bd-195b-52ff-bf57-f888d174a0af
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   adelic Lift 4a9a9939a1b9: P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   adelic Lift 4a9a9939a1b9
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   adelic Lift 4a9a9939a1b9 construction uses the P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   adelic Lift 4a9a9939a1b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L191-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L191-L204

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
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

theorem P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_4a9a9939a1b9 {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (hhol : MDiff f)
    (B : HarishChandra.gl 2) (g : AdelicGL ℚ 2) :
    (gl2ArchRep (UniversalEnvelopingAlgebra.ι ℂ B) ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ :
        AdelicGL ℚ 2 → ℂ) g =
      gl2WeightChar k B * adelicLift N k f g +
        gl2HolCoeff B * entryLiftKappa k (f ∘ ofComplex) (decompGL N g) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«gl2ArchRep_ι_adelicLift» := P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_4a9a9939a1b9
