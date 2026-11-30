-- Prove2me | Theorems.hex_78.hex_4a.Thm_GlobalTheory_ArcQ_Isolate_int_eq_of_weighted_sum_eq_with_small_errors
-- name    : GlobalTheory.ArcQ.Isolate.int_eq_of_weighted_sum_eq_with_small_errors
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:24:00.38626+00:00
-- url     : https://prove2.me/theorems/784aec65-c455-52c7-a462-d4dbe1437db6
-- title:
--   Isolate: int eq of weighted sum eq with small errors
-- statement:
--   The Isolate construction uses the int eq of weighted sum eq with small errors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IntEqOfWeightedSumEqWithSmallErrors.lean#L231-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IntEqOfWeightedSumEqWithSmallErrors.lean#L231-L258

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.Isolate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.ArcQ.Isolate.int_eq_of_weighted_sum_eq_with_small_errors (M R A B : ℝ) (i j : ℤ) (hi : (0 : ℝ) ≤ i) (hj : (0 : ℝ) ≤ j) (hM : 0 ≤ M)
    (hR : M * (2 * j + 1) < R) (hA : |A| ≤ M * i) (hB : |B| ≤ M * j) (h : R * i + A = R * j + B) : i = j := by sorry
