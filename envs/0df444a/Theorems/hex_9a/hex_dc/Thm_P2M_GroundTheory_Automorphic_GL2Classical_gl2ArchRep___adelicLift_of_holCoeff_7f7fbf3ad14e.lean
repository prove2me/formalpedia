-- Prove2me | Theorems.hex_9a.hex_dc.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_of_holCoeff_7f7fbf3ad14e
-- name    : P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_of_holCoeff_7f7fbf3ad14e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:28:31.761949+00:00
-- url     : https://prove2.me/theorems/9adca319-4b3d-5ca9-a51e-b6b05b0a3df3
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   adelic Lift of hol Coeff 7f7fbf3ad14e: P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   adelic Lift of hol Coeff 7f7fbf3ad14e
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   adelic Lift of hol Coeff 7f7fbf3ad14e construction uses the P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   adelic Lift of hol Coeff 7f7fbf3ad14e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L206-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L206-L214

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

theorem P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_of_holCoeff_7f7fbf3ad14e {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (hhol : MDiff f)
    {B : HarishChandra.gl 2} (hB : gl2HolCoeff B = 0) :
    gl2ArchRep (UniversalEnvelopingAlgebra.ι ℂ B) ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ =
      gl2WeightChar k B • ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«gl2ArchRep_ι_adelicLift_of_holCoeff» := P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___adelicLift_of_holCoeff_7f7fbf3ad14e
