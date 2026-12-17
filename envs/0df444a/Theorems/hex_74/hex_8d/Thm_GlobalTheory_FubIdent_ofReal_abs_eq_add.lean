-- Prove2me | Theorems.hex_74.hex_8d.Thm_GlobalTheory_FubIdent_ofReal_abs_eq_add
-- name    : GlobalTheory.FubIdent.ofReal_abs_eq_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:28.054839+00:00
-- url     : https://prove2.me/theorems/748df363-63d3-5419-b48a-b34ffdee29f6
-- title:
--   Fub Ident: of Real abs eq add
-- statement:
--   The Fub Ident construction uses the of Real abs eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralDensityFormula.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralDensityFormula.lean#L21-L24

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOffClosedSubsetStatement
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFibreOverCellStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDensityChartStatement
import Definitions.hex_b0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPositiveNegativePartsStatement
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralDensityFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open GlobalTheory GlobalTheory.FubIdent

theorem GlobalTheory.FubIdent.ofReal_abs_eq_add (t : ℝ) : ENNReal.ofReal |t| = ENNReal.ofReal t + ENNReal.ofReal (-t) := by sorry
