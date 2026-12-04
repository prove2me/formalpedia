-- Prove2me | Theorems.hex_b1.hex_16.Thm_GroundTheory_Automorphic_GL2Classical_cayleyGL2_conj_zero_one
-- name    : GroundTheory.Automorphic.GL2Classical.cayleyGL2_conj_zero_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:01:41.566152+00:00
-- url     : https://prove2.me/theorems/b11688e6-1b50-50cb-8fb2-1712e4d5297d
-- title:
--   GL2 Classical: cayley GL2 conj zero one
-- statement:
--   The GL2 Classical construction uses the cayley GL2 conj zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L233-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L233-L238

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

theorem GroundTheory.Automorphic.GL2Classical.cayleyGL2_conj_zero_one :
    (cayleyGL2 : HarishChandra.gl 2) * HarishChandra.E (0, 1) *
      ((cayleyGL2⁻¹ : (HarishChandra.gl 2)ˣ) : HarishChandra.gl 2) = !![Complex.I, 1; 1, -Complex.I] := by sorry
