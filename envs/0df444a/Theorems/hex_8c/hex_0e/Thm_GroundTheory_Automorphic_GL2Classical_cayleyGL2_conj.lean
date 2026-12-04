-- Prove2me | Theorems.hex_8c.hex_0e.Thm_GroundTheory_Automorphic_GL2Classical_cayleyGL2_conj
-- name    : GroundTheory.Automorphic.GL2Classical.cayleyGL2_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:27:33.169826+00:00
-- url     : https://prove2.me/theorems/8c0e3817-0468-529d-b78b-c5990ce03dc4
-- title:
--   GL2 Classical: cayley GL2 conj
-- statement:
--   The GL2 Classical construction uses the cayley GL2 conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L222-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L222-L224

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

theorem GroundTheory.Automorphic.GL2Classical.cayleyGL2_conj (a : Fin 2 × Fin 2) :
    (cayleyGL2 : HarishChandra.gl 2) * HarishChandra.E a * ((cayleyGL2⁻¹ : (HarishChandra.gl 2)ˣ) : HarishChandra.gl 2) =
      !![1, 0; -Complex.I, 1] * Matrix.single a.1 a.2 1 * !![1, 0; Complex.I, 1] := by sorry
