-- Prove2me | Theorems.hex_bc.hex_eb.Thm_GroundTheory_Automorphic_GL2Classical_exists_finiteDiagonal_mul_pos
-- name    : GroundTheory.Automorphic.GL2Classical.exists_finiteDiagonal_mul_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:35:54.805333+00:00
-- url     : https://prove2.me/theorems/bceb59b9-c5fb-534c-9c97-194d2ee14032
-- title:
--   GL2 Classical: exists finite Diagonal mul pos
-- statement:
--   The GL2 Classical construction uses the exists finite Diagonal mul pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L324-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L324-L339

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
variable (N)

theorem GroundTheory.Automorphic.GL2Classical.exists_finiteDiagonal_mul_pos (w : FiniteAdelicGL ℚ 2) (h : GL (Fin 2) ℝ) :
    ∃ γ : GL (Fin 2) ℚ, ∃ u ∈ Gamma0Level N, w = finiteDiagonal ℚ 2 γ * u ∧
      0 < ((toReal γ)⁻¹ * h).det.val := by sorry
