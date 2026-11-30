-- Prove2me | Theorems.hex_b6.hex_22.Thm_P2M_GlobalTheory_T_log_factorial_pow_mul_factorial_pow_le__4325e53b79a6
-- name    : P2M_GlobalTheory_T_log_factorial_pow_mul_factorial_pow_le__4325e53b79a6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:12.200603+00:00
-- url     : https://prove2.me/theorems/b62287b8-9df2-56a5-8c27-58763f2f5bc3
-- title:
--   P2 M Global Theory T log factorial pow mul factorial pow le  4325e53b79a6: P2 M Global Theory T log factorial pow mul factorial pow le  4325e53b79a6
-- statement:
--   The P2 M Global Theory T log factorial pow mul factorial pow le  4325e53b79a6 construction uses the P2 M Global Theory T log factorial pow mul factorial pow le  4325e53b79a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LogFactorialPowMulFactorialPowLeStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LogFactorialPowMulFactorialPowLeStatement.lean#L14-L15

import Mathlib
import Definitions.hex_14.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogFactorialPowMulFactorialPowLe
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_44.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogFactorialPowMulFactorialPowLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_log_factorial_pow_mul_factorial_pow_le__4325e53b79a6 : ∀ (n R₀ : ℕ) (R : ℝ), 1 ≤ R → (R₀ : ℝ) ≤ R → Real.log (((n.factorial) ^ (2 * R₀) * (R₀.factorial) ^ n : ℕ) : ℝ) ≤ 4 * (n : ℝ) * R * Real.log (n * R) := by sorry

alias «GlobalTheory».«T».«log_factorial_pow_mul_factorial_pow_le'» := P2M_GlobalTheory_T_log_factorial_pow_mul_factorial_pow_le__4325e53b79a6
