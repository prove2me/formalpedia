-- Prove2me | Theorems.hex_7e.hex_78.Thm_GlobalTheory_T_potentials_bounded_by_positive
-- name    : GlobalTheory.T.potentials_bounded_by_positive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:26:19.258471+00:00
-- url     : https://prove2.me/theorems/7e78dd1b-fe83-5d57-b298-5577275138d6
-- title:
--   T: potentials bounded by positive
-- statement:
--   The T construction uses the potentials bounded by positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialsBoundedByPositiveStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialsBoundedByPositiveStatement.lean#L17-L18

import Mathlib
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositive
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_a2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositiveStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.potentials_bounded_by_positive : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (At : FinHolAtlas e X) (α : LocPot X) (m : ℕ) (Λ : Fin m → LocPot X), IsPotential At α → ReciprocityTheory.AnForm.M.IsPosPot At α → (∀ i, IsPotential At (Λ i)) → ∃ K : Fin m → ℝ, ∀ i, 0 ≤ K i ∧ GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.FormBoundedBy At α (Λ i) (K i) := by sorry
