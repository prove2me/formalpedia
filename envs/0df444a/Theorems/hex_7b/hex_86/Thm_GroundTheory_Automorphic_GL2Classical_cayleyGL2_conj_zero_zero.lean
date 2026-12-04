-- Prove2me | Theorems.hex_7b.hex_86.Thm_GroundTheory_Automorphic_GL2Classical_cayleyGL2_conj_zero_zero
-- name    : GroundTheory.Automorphic.GL2Classical.cayleyGL2_conj_zero_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:58:59.929916+00:00
-- url     : https://prove2.me/theorems/7b86d55a-18fb-5f40-ba5d-10b8b0bc36bd
-- title:
--   GL2 Classical: cayley GL2 conj zero zero
-- statement:
--   The GL2 Classical construction uses the cayley GL2 conj zero zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L226-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L226-L231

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

theorem GroundTheory.Automorphic.GL2Classical.cayleyGL2_conj_zero_zero :
    (cayleyGL2 : HarishChandra.gl 2) * HarishChandra.E (0, 0) *
      ((cayleyGL2⁻¹ : (HarishChandra.gl 2)ˣ) : HarishChandra.gl 2) = !![1, 0; -Complex.I, 0] := by sorry
