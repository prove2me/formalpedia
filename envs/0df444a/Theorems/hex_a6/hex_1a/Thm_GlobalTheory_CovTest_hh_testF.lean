-- Prove2me | Theorems.hex_a6.hex_1a.Thm_GlobalTheory_CovTest_hh_testF
-- name    : GlobalTheory.CovTest.hh_testF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:59:13.694478+00:00
-- url     : https://prove2.me/theorems/a61aba8e-ff46-5a32-969b-95741a741f62
-- title:
--   Cov Test: hh test F
-- statement:
--   The Cov Test construction uses the hh test F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestFunctionFlagEigenvalue.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestFunctionFlagEigenvalue.lean#L17-L33

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HhPowerSumEqBoundaryFormStatement
import Definitions.hex_fb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegreeStatement
import Definitions.hex_0a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryFormEqBlockMinusLowStatement
import Definitions.hex_37.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSumStatement
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestFunctionFlagEigenvalue
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.FlagForm

theorem GlobalTheory.CovTest.hh_testF : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.ArDegree → ArCalc → RegularAlteration → ∀ (D : D7) (Y : DV.ShimX D.what₂.Tau) (hh : Fn Y),
    GlobalTheory.FlagZ.IsHh D.what₂.Tau Y.N hh → hh (testF Y) = (1 / (Y.j : ℝ) - 1 / ((Y.N : ℝ) - Y.j) - 1) * testI Y := by sorry
