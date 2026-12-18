-- Prove2me | Theorems.hex_ae.hex_b1.Thm_GlobalTheory_T_arithmetic_degree_difference_tends_zero
-- name    : GlobalTheory.T.arithmetic_degree_difference_tends_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:11:30.074171+00:00
-- url     : https://prove2.me/theorems/aeb117e1-b89d-54f3-a8c2-d8be2b3845be
-- title:
--   T: arithmetic degree difference tends zero
-- statement:
--   The T construction uses the arithmetic degree difference tends zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeDifferenceTendsZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeDifferenceTendsZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeDifferenceTendsZero
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeDifferenceTendsZeroStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arithmetic_degree_difference_tends_zero : Hypotheses2 → HypothesesH → OnObj fun D O _ _ _ _ => ∀ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ B : ℝ, 2 ≤ B → ∀ u : D.what₂.Tau → Fin O.N → ℝ, Filter.Tendsto (fun R : ℝ => O.Y.arDeg (GlobalTheory.FlagAr.setB O.Y B) R (linRoot u ^ (Formalism.DegreeFormula.dimFl D.what₂.Tau O.N + 1)) - (GlobalTheory.ShFam.Pad.arIn O.s O.Φ (GlobalTheory.ShFam.metsOf x' O.Φ)).arDeg (GlobalTheory.FlagAr.setB O.Y B) R (linRoot u ^ (Formalism.DegreeFormula.dimFl D.what₂.Tau O.N + 1))) Filter.atTop (nhds 0) := by sorry
