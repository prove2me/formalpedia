-- Prove2me | Theorems.hex_c5.hex_e0.Thm_GlobalTheory_PoinBase_poincare_curvBound
-- name    : GlobalTheory.PoinBase.poincare_curvBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:38:57.552683+00:00
-- url     : https://prove2.me/theorems/c5e05944-2e6d-509a-b64d-c1c90e6fd928
-- title:
--   Poin Base: poincare curv Bound
-- statement:
--   The Poin Base construction uses the poincare curv Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingNormBound.lean#L28-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingNormBound.lean#L28-L73

import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryDataToroidalSectionStatement
import Definitions.hex_bf.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositivePotentialCompactStatement
import Definitions.hex_a2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositiveStatement
import Definitions.hex_ac.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionDiagonalInteriorEmptyStatement
import Definitions.hex_f5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormContinuousStatement
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotentialStatement
import Definitions.hex_4e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingNormBound
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory GlobalTheory.PoinBase
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsAdmissibleConst)

theorem GlobalTheory.PoinBase.poincare_curvBound : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) [CompactSpace (CxPts (genStr s.T.Z) σ)], ∃ (α : LocPot (CxPts (genStr s.T.Z) σ)) (Λ : Fin x.m → LocPot (CxPts (genStr s.T.Z) σ)) (sg : Fin x.m → CxPts (genStr s.T.Z) σ → CxPts (genStr s.T.Z) σ → ℂ) (t C : ℝ), IsBoundarySetting (manifold s.T.Z σ).finAtlas α Λ sg t ∧ (∀ i y, normSec (Λ i) (sg i) y = x.nrm σ i y) ∧ (∀ i, Continuous (x.nrm σ i)) ∧ boundary sg = {y | ¬ Inner y} ∧ CurvBound x σ (poincarePot α Λ sg t) C := by sorry
