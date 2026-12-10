-- Prove2me | Theorems.hex_4d.hex_68.Thm_GlobalTheory_T_isIntegral_of_forall_valuation_le_one_of_fg
-- name    : GlobalTheory.T.isIntegral_of_forall_valuation_le_one_of_fg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:59:31.780671+00:00
-- url     : https://prove2.me/theorems/4d684255-bbf3-502b-8d44-8fd4b23fb289
-- title:
--   T: is Integral of forall valuation le one of fg
-- statement:
--   The T construction uses the is Integral of forall valuation le one of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForallRealValuationLeOneStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForallRealValuationLeOneStatement.lean#L9-L10

import Mathlib
import Definitions.hex_60.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForallRealValuationLeOne
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_ce.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForallRealValuationLeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp GlobalTheory.DegVal GlobalTheory.CovTop ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegral_of_forall_valuation_le_one_of_fg : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω], (⊤ : IntermediateField K Ω).FG → ∀ (A : Subalgebra K Ω), A.FG → ∀ t : Ω, (∀ ν : Valuation Ω ℝ≥0, (∀ a ∈ A, ν a ≤ 1) → ν t ≤ 1) → IsIntegral A t := by sorry
