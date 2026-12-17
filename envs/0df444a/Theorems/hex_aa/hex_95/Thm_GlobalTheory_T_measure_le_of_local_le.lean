-- Prove2me | Theorems.hex_aa.hex_95.Thm_GlobalTheory_T_measure_le_of_local_le
-- name    : GlobalTheory.T.measure_le_of_local_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:33.959263+00:00
-- url     : https://prove2.me/theorems/aa9525c4-db10-5d78-9f3a-945b7992a0b8
-- title:
--   T: measure le of local le
-- statement:
--   The T construction uses the measure le of local le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureLeOfLocalLeStatement.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureLeOfLocalLeStatement.lean#L19-L20

import Mathlib
import Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureLeOfLocalLe
import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOffClosedSubsetStatement
import Definitions.hex_a0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureLeOfLocalLeStatement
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

theorem GlobalTheory.T.measure_le_of_local_le : ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (M M' : Measure X) (S : X → Set X) (W : Set X), (∀ x, IsOpen (S x)) → (∀ x ∈ W, x ∈ S x) → M Wᶜ = 0 → (∀ x ∈ W, ∀ A : Set X, MeasurableSet A → A ⊆ S x → M A ≤ M' A) → M ≤ M' := by sorry
