-- Prove2me | Theorems.hex_8d.hex_de.Thm_GlobalTheory_ArchLim_ChTwoDens_chTwo_sum_right
-- name    : GlobalTheory.ArchLim.ChTwoDens.chTwo_sum_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:35:20.155969+00:00
-- url     : https://prove2.me/theorems/8ddea569-87eb-5f7d-93ea-78fb265977a5
-- title:
--   Ch Two Dens: ch Two sum right
-- statement:
--   The Ch Two Dens construction uses the ch Two sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityChartFormula.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityChartFormula.lean#L156-L164

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsForm
import Definitions.hex_5e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityChartFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.ChTwoDens
variable {n r : ℕ} {H K : V n → Matrix (Fin r) (Fin r) ℂ} {z : V n}

theorem GlobalTheory.ArchLim.ChTwoDens.chTwo_sum_right (h : MContDiffAt 2 H z) (hu : IsUnit (H z).det) (x y : Fin n → ℂ) (u : Fin n → V n)
    (ξ ξ' : V n) : chTwo H z ξ (∑ a, x a • u a) ξ' (∑ c, y c • u c) =
      ∑ a, ∑ c, star (x a) * star (y c) * chTwo H z ξ (u a) ξ' (u c) := by sorry
