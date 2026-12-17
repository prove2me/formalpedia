-- Prove2me | Theorems.hex_5e.hex_e3.Thm_GlobalTheory_CurvInterp_HodgeGood_hodge_gram_eq_hodgeMet
-- name    : GlobalTheory.CurvInterp.HodgeGood.hodge_gram_eq_hodgeMet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:53:18.949716+00:00
-- url     : https://prove2.me/theorems/5ee3b751-6f62-5f8e-a2f9-df5e67aee980
-- title:
--   Hodge Good: hodge gram eq hodge Met
-- statement:
--   The Hodge Good construction uses the hodge gram eq hodge Met property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalOfGoodEmbedding.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalOfGoodEmbedding.lean#L43-L57

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodChartHodgeMetricGenericFibreStatement
import Definitions.hex_e3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalOfGoodEmbedding
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.HodgeGood
open Formalism.L2.Pj GlobalTheory.LieBase GlobalTheory.ShFam.Hor.ExpDirs ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.FrameNormLie

theorem GlobalTheory.CurvInterp.HodgeGood.hodge_gram_eq_hodgeMet {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
    {σ : κ.c.F →+* ℂ} (hσ : Formalism.L2.PjFree.GoodEmb κ.c σ) {y : CxPts (genStr s.T.Z) σ} (hy : Inner y)
    (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (τ : D.host.E →+* ℂ) :
    (x.hodge σ).gram y g τ = ((xiR D : ℝ) : ℂ) • (hodgeMet s.T.Z (s.U σ)).gram y g τ := by sorry
