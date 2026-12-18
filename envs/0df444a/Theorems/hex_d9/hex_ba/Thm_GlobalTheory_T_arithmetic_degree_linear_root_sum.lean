-- Prove2me | Theorems.hex_d9.hex_ba.Thm_GlobalTheory_T_arithmetic_degree_linear_root_sum
-- name    : GlobalTheory.T.arithmetic_degree_linear_root_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:52:31.341937+00:00
-- url     : https://prove2.me/theorems/d9ba3aa6-2d4d-531a-8878-9ed21b863e5e
-- title:
--   T: arithmetic degree linear root sum
-- statement:
--   The T construction uses the arithmetic degree linear root sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeLinearRootSumStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeLinearRootSumStatement.lean#L12-L13

import Mathlib
import Definitions.hex_65.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeLinearRootSum
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_8a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeLinearRootSumStatement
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arithmetic_degree_linear_root_sum : Hypotheses2 → HypothesesH → OnObj fun D O A T H h => ∀ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ B : ℝ, 2 ≤ B → ∀ R : ℝ, Real.exp 2 ≤ R → ∀ u : Wt O.Y, (GlobalTheory.ShFam.Pad.arIn O.s O.Φ (GlobalTheory.ShFam.metsOf x' O.Φ)).arDeg (setB O.Y B) R (linRoot u ^ (dimY O.Y + 1)) = ∑ c, (T.K B c).top (T.L B c u + (T.K B c).ar (psiOf h x' R u c)) := by sorry
