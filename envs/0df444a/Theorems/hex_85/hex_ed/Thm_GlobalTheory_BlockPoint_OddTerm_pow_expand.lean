-- Prove2me | Theorems.hex_85.hex_ed.Thm_GlobalTheory_BlockPoint_OddTerm_pow_expand
-- name    : GlobalTheory.BlockPoint.OddTerm.pow_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:53:55.317009+00:00
-- url     : https://prove2.me/theorems/85ed842c-53a2-5978-971b-ccdfce7997cf
-- title:
--   Odd Term: pow expand
-- statement:
--   The Odd Term construction uses the pow expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundlePullbackMetricCurvature.lean#L125-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundlePullbackMetricCurvature.lean#L125-L132

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_d6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricLineExp
import Definitions.hex_a2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormPowersLinear
import Definitions.hex_f8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionSwapLineFamilyStatement
import Definitions.hex_c6.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoFlagRationalSectionsStatement
import Definitions.hex_e3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleRegularBaseFirstStatement
import Definitions.hex_5e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleRegularBaseSecondStatement
import Definitions.hex_7a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricCurvature
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory.Cartier GlobalTheory.CovTest.SwapLine
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.OddTerm
open HermLB

theorem GlobalTheory.BlockPoint.OddTerm.pow_expand (j : ℕ) : ((X 3 + X 4 - 2 * X 0) ^ (2 * j) : MvPolynomial (Fin 5) ℝ) = (X 4 - X 3) ^ (2 * j) +
    ∑ i ∈ Finset.range j, 4 * ((X 4 - X 0) * ((X 3 - X 0) *
      ((X 3 + X 4 - 2 * X 0) ^ (2 * i) * (X 4 - X 3) ^ (2 * (j - 1 - i))))) := by sorry
