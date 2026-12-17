-- Prove2me | Theorems.hex_9c.hex_a7.Thm_GlobalTheory_T_irreducible_analytic_in_finite_union
-- name    : GlobalTheory.T.irreducible_analytic_in_finite_union
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:28.534197+00:00
-- url     : https://prove2.me/theorems/9ca7e740-21c3-5fed-afe7-a78b32cf3542
-- title:
--   T: irreducible analytic in finite union
-- statement:
--   The T construction uses the irreducible analytic in finite union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnionStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleAnalyticInFiniteUnionStatement.lean#L17-L18

import Mathlib
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAnalyticInFiniteUnion
import Mathlib
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapCompSpMap
import Definitions.hex_ef.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAnalyticInFiniteUnionStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.HorComp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.irreducible_analytic_in_finite_union : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (At : FinHolAtlas d X) (C : Set X) (r : ℕ) (Zs : Fin r → Set X), IsIrreducibleAnalytic At C → (∀ i, At.IsAnalyticSubset (Zs i)) → C ⊆ ⋃ i, Zs i → ∃ i, C ⊆ Zs i := by sorry
