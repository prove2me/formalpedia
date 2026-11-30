-- Prove2me | Theorems.hex_cd.hex_1c.Thm_GroundTheory_Automorphic_GL2Classical_archLift_mul_left
-- name    : GroundTheory.Automorphic.GL2Classical.archLift_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:56.628114+00:00
-- url     : https://prove2.me/theorems/cd1cafed-2443-5d99-ab55-41b1306b9e31
-- title:
--   GL2 Classical: arch Lift mul left
-- statement:
--   The GL2 Classical construction uses the arch Lift mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L234-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L234-L239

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

theorem GroundTheory.Automorphic.GL2Classical.archLift_mul_left (f : ℍ → ℂ) {δ y : GL (Fin 2) ℝ} (hδ : 0 < δ.det.val) (hy : 0 < y.det.val) :
    (δ.det.val : ℂ) ^ (k - 1) * archLift k f (δ * y) =
      (Real.sqrt δ.det.val : ℂ) ^ k * archLift k (f ∣[k] δ) y := by sorry
