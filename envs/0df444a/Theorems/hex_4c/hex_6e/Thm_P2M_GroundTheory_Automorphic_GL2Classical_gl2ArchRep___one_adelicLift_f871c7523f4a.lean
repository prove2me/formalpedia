-- Prove2me | Theorems.hex_4c.hex_6e.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___one_adelicLift_f871c7523f4a
-- name    : P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___one_adelicLift_f871c7523f4a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:13.414096+00:00
-- url     : https://prove2.me/theorems/4c6edefa-a3d3-5c30-ad91-257a775b0781
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   one adelic Lift f871c7523f4a: P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   one adelic Lift f871c7523f4a
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   one adelic Lift f871c7523f4a construction uses the P2 M Ground Theory Automorphic GL2 Classical gl2 Arch Rep   one adelic Lift f871c7523f4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L298-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L298-L306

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

theorem P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___one_adelicLift_f871c7523f4a {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (hhol : MDiff f) :
    gl2ArchRep (UniversalEnvelopingAlgebra.ι ℂ (1 : HarishChandra.gl 2))
      ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ = 0 := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«gl2ArchRep_ι_one_adelicLift» := P2M_GroundTheory_Automorphic_GL2Classical_gl2ArchRep___one_adelicLift_f871c7523f4a
