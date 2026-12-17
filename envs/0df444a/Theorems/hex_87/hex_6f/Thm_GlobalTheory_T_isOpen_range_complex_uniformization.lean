-- Prove2me | Theorems.hex_87.hex_6f.Thm_GlobalTheory_T_isOpen_range_complex_uniformization
-- name    : GlobalTheory.T.isOpen_range_complex_uniformization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:46.396506+00:00
-- url     : https://prove2.me/theorems/876fa365-26a2-523e-b45c-085c3af17021
-- title:
--   T: is Open range complex uniformization
-- statement:
--   The T construction uses the is Open range complex uniformization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenRangeComplexUniformizationStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenRangeComplexUniformizationStatement.lean#L15-L16

import Mathlib
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRangeComplexUniformization
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Definitions.hex_a9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRangeComplexUniformizationStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_29.hex_6f.Thm_GlobalTheory_FlatDegreeCompare_IsEigData_up
import Theorems.hex_0b.hex_4c.Thm_GlobalTheory_ShFam_Hor_Mark_IsEx_up
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_12.hex_6b.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_up
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.T.isOpen_range_complex_uniformization : ∀ (D : D7) (O : Setup D) (c : O.s.Comp) (M : DRBase O c) (σ : O.κ.c.F →+* ℂ), IsOpen (Set.range (up M.b rfl σ)) := by sorry
