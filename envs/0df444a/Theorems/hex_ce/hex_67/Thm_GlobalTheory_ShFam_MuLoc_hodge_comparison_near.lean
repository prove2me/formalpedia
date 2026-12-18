-- Prove2me | Theorems.hex_ce.hex_67.Thm_GlobalTheory_ShFam_MuLoc_hodge_comparison_near
-- name    : GlobalTheory.ShFam.MuLoc.hodge_comparison_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:30:45.098338+00:00
-- url     : https://prove2.me/theorems/ce677bd8-fedc-5c64-ac4f-db5c1ba336e3
-- title:
--   Mu Loc: hodge comparison near
-- statement:
--   The Mu Loc construction uses the hodge comparison near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramBoundedByHodge.lean#L31-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramBoundedByHodge.lean#L31-L133

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_b7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegLogCoordLeRadiusStatement
import Definitions.hex_13.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordBoundLocalStatement
import Definitions.hex_d2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependentStatement
import Definitions.hex_21.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnLogChartStatement
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPositiveLogChartStatement
import Definitions.hex_0b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodge
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MuLoc
set_option maxHeartbeats 1000000

theorem GlobalTheory.ShFam.MuLoc.hodge_comparison_near : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ), Formalism.L2.PjFree.GoodEmb κ.c σ → ∀ y₀ : CxPts (genStr s.T.Z) σ, ∃ U ∈ 𝓝 y₀, ∃ (C : ℝ) (k : ℕ), ∀ y ∈ U, ¬ LiesIn y (genBd s.T.Z) → ∀ (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (τ : D.host.E →+* ℂ) (v : Fin (S.Dw.mult τ) → ℂ), (star v ⬝ᵥ x.gram y g τ *ᵥ v).re ≤ C * x.r σ y ^ k * (star v ⬝ᵥ (x.hodge σ).gram y g τ *ᵥ v).re ∧ (star v ⬝ᵥ (x.hodge σ).gram y g τ *ᵥ v).re ≤ C * x.r σ y ^ k * (star v ⬝ᵥ x.gram y g τ *ᵥ v).re := by sorry
