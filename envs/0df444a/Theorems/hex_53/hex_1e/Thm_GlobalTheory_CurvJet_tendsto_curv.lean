-- Prove2me | Theorems.hex_53.hex_1e.Thm_GlobalTheory_CurvJet_tendsto_curv
-- name    : GlobalTheory.CurvJet.tendsto_curv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:55.030935+00:00
-- url     : https://prove2.me/theorems/531ec069-0138-5758-ac52-48af0c9de756
-- title:
--   Curv Jet: tendsto curv
-- statement:
--   The Curv Jet construction uses the tendsto curv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMixCurvatureLimit.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMixCurvatureLimit.lean#L49-L60

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMixCurvatureLimit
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
noncomputable section
open GlobalTheory GlobalTheory.CurvJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {j k : WithTop ℕ∞} {m : ℕ}

theorem GlobalTheory.CurvJet.tendsto_curv {A : ℝ × E → Matrix (Fin m) (Fin m) ℂ} {c₀ : ℝ} {u : E}
    (h : MContDiffAt 2 A (c₀, u)) (hu : IsUnit (A (c₀, u)).det) (ξ η : E) :
    Tendsto (fun c : ℝ => curv (fun x => A (c, x)) u ξ η) (𝓝 c₀)
      (𝓝 (curv (fun x => A (c₀, x)) u ξ η)) := by sorry
