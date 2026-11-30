-- Prove2me | Theorems.hex_71.hex_55.Thm_GroundTheory_Automorphic_GL2Classical_unipMatrix_eval
-- name    : GroundTheory.Automorphic.GL2Classical.unipMatrix_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:55.193079+00:00
-- url     : https://prove2.me/theorems/7155e15a-5e38-5ec6-aef3-2e1714698415
-- title:
--   GL2 Classical: unip Matrix eval
-- statement:
--   The GL2 Classical construction uses the unip Matrix eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L25-L29

import Mathlib
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_1c.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Periodic
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.unipMatrix_eval {R : Type*} [CommRing R] (y : R) :
    unipMatrix (n := 2) (r := 1) (fun _ => y) 0 0 = 1 ∧ unipMatrix (n := 2) (r := 1) (fun _ => y) 0 1 = y ∧
      unipMatrix (n := 2) (r := 1) (fun _ => y) 1 0 = 0 ∧
        unipMatrix (n := 2) (r := 1) (fun _ => y) 1 1 = 1 := by sorry
