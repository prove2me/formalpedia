-- Prove2me | Theorems.hex_cf.hex_00.Thm_GlobalTheory_T_exp_coord_bound_local
-- name    : GlobalTheory.T.exp_coord_bound_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:03:23.964485+00:00
-- url     : https://prove2.me/theorems/cf003efb-5fe6-59fb-a70b-f977e6c34e17
-- title:
--   T: exp coord bound local
-- statement:
--   The T construction uses the exp coord bound local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpCoordBoundLocalStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpCoordBoundLocalStatement.lean#L10-L11

import Mathlib
import Definitions.hex_5e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordBoundLocal
import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_13.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordBoundLocalStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exp_coord_bound_local : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) (n g : ℕ) (e : OpenPartialHomeomorph (CxPts (genStr s.T.Z) σ) (Fin n → ℂ)) (ex : ExpMaps s.T.Z σ g), IsExpChart e ex → ∀ y₀ ∈ e.source, ∃ U ∈ 𝓝 y₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ∀ (f : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (W : Letter S.Dw → Fin g → ℂ), Dirs (Z := s.T.Z) ⟨y, f⟩ (fun w => (ex y w).left) W → ∀ (τ : D.host.E →+* ℂ) (v : Fin (S.Dw.mult τ) → ℂ), ‖∑ b, v b • W ⟨τ, b⟩‖ ^ 2 ≤ C * (star v ⬝ᵥ x.gram y f τ *ᵥ v).re ∧ (star v ⬝ᵥ x.gram y f τ *ᵥ v).re ≤ C * ‖∑ b, v b • W ⟨τ, b⟩‖ ^ 2 := by sorry
