-- Prove2me | Theorems.hex_88.hex_10.Thm_GlobalTheory_Mean4O_TieArObj_tieAr_onObj
-- name    : GlobalTheory.Mean4O.TieArObj.tieAr_onObj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:50:56.525257+00:00
-- url     : https://prove2.me/theorems/8810d930-4cb3-5fd8-9e46-ef4a9c259314
-- title:
--   Tie Ar Obj: tie Ar on Obj
-- statement:
--   The Tie Ar Obj construction uses the tie Ar on Obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeOfHyp.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeOfHyp.lean#L15-L40

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithmeticVarietyCoverStatement
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInducedMetricApproximationStatement
import Definitions.hex_66.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.TrueGeo GlobalTheory.ArInt ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.TieArObj

theorem GlobalTheory.Mean4O.TieArObj.tieAr_onObj : Hypotheses2 → HypothesesH → OnObj fun _ _ A _ _ _ => TieAr A := by sorry
