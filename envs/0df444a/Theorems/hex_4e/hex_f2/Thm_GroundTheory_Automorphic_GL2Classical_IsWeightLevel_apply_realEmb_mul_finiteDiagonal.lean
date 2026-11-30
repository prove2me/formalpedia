-- Prove2me | Theorems.hex_4e.hex_f2.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_apply_realEmb_mul_finiteDiagonal
-- name    : GroundTheory.Automorphic.GL2Classical.IsWeightLevel.apply_realEmb_mul_finiteDiagonal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:58.176133+00:00
-- url     : https://prove2.me/theorems/4ef293f6-62c3-5d9f-8ca6-5e63ea9caef6
-- title:
--   Is Weight Level: apply real Emb mul finite Diagonal
-- statement:
--   The Is Weight Level construction uses the apply real Emb mul finite Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L199-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Cuspidal.lean#L199-L207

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

theorem GroundTheory.Automorphic.GL2Classical.IsWeightLevel.apply_realEmb_mul_finiteDiagonal {φ : AdelicGL ℚ 2 → ℂ}
    (hφ : IsWeightLevel N k φ) (γ : GL (Fin 2) ℚ) (h : GL (Fin 2) ℝ) {u : FiniteAdelicGL ℚ 2}
    (hu : u ∈ Gamma0Level N) :
    φ (realEmb h * finEmb ℚ 2 (finiteDiagonal ℚ 2 γ * u)) = φ (realEmb ((toReal γ)⁻¹ * h)) := by sorry
