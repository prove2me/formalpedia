-- Prove2me | Theorems.hex_a2.hex_ce.Thm_GlobalTheory_T_cauchy_log_sqrt_tendsto
-- name    : GlobalTheory.T.cauchy_log_sqrt_tendsto
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:18:28.938142+00:00
-- url     : https://prove2.me/theorems/a2ce0d78-f2f5-58c2-a994-71242747b0d9
-- title:
--   T: cauchy log sqrt tendsto
-- statement:
--   The T construction uses the cauchy log sqrt tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CauchyLogSqrtTendstoStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CauchyLogSqrtTendstoStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendsto
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_6e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendstoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cauchy_log_sqrt_tendsto : ∀ (F : ℝ → ℝ) (C R₀ : ℝ) (d : ℕ), (∀ R R' : ℝ, R₀ ≤ R → R ≤ R' → |F R - F R'| ≤ C * Real.log R ^ d / Real.sqrt R) → ∃ L, Tendsto F atTop (𝓝 L) := by sorry
