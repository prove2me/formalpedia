-- Prove2me | Theorems.hex_b0.hex_e2.Thm_GlobalTheory_PairMain_pairSt
-- name    : GlobalTheory.PairMain.pairSt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:08:43.436152+00:00
-- url     : https://prove2.me/theorems/b0e225c6-45fb-596f-ad82-3a3da0e43e7e
-- title:
--   Pair Main: pair St
-- statement:
--   The Pair Main construction uses the pair St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/PairMain.lean#L553-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/PairMain.lean#L553-L582

import Mathlib
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_26.hex_9e.Def_Development_AutomorphicArithmetic_DivisorFrames_PdegEqOfIsDeg
import Definitions.hex_c6.hex_6f.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericIsoSectionsLog
import Definitions.hex_98.hex_c5.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMetricGenericOpen
import Definitions.hex_01.hex_28.Def_Development_AutomorphicArithmetic_DivisorFrames_ArithmeticFunctionInducedBound
import Definitions.hex_d0.hex_bf.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointDiscreteValuation
import Definitions.hex_15.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointCharts
import Definitions.hex_d9.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompatAlt
import Definitions.hex_21.hex_b5.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointLatticeNorm
import Definitions.hex_17.hex_8d.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointHeightCompat
import Definitions.hex_77.hex_af.Def_Development_AutomorphicArithmetic_LocalEmbeddings_PairMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.Mean4O
open scoped Classical
open GlobalTheory GlobalTheory.PairMain
open GlobalTheory.PairTerm

theorem GlobalTheory.PairMain.pairSt : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.PairTerm.PairSt := by sorry
