-- Prove2me | Theorems.hex_73.hex_d6.Thm_GlobalTheory_ArchLim_tendsto_curv_eigMetAt
-- name    : GlobalTheory.ArchLim.tendsto_curv_eigMetAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:48:12.500537+00:00
-- url     : https://prove2.me/theorems/73d6bef9-33ba-5a40-bafb-4daf91be7c17
-- title:
--   Arch Lim: tendsto curv eig Met At
-- statement:
--   The Arch Lim construction uses the tendsto curv eig Met At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenCurvatureTendstoHodge.lean#L21-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenCurvatureTendstoHodge.lean#L21-L76

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_06.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenGramSmoothStatement
import Definitions.hex_8f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryDistanceSmoothInteriorStatement
import Definitions.hex_e8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMixCurvatureLimitStatement
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenCurvatureTendstoHodge
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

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

theorem GlobalTheory.ArchLim.tendsto_curv_eigMetAt : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) (n : ℕ) (U : Set (V n)) (a : V n → CxFr s.T.Z σ), IsOpen U → HolFam U a → ContinuousOn (fun u => (a u).1) U → ∀ u ∈ U, Inner (a u).1 → ∀ (τ : D.host.E →+* ℂ) (ξ η : V n), Tendsto (fun R : ℝ => curv (eigGram (x.eigMetAt σ (some R)) a τ) u ξ η) atTop (𝓝 (curv (eigGram (x.hodge σ) a τ) u ξ η)) := by sorry
