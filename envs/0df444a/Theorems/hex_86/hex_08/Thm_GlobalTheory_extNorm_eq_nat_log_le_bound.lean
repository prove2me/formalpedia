-- Prove2me | Theorems.hex_86.hex_08.Thm_GlobalTheory_extNorm_eq_nat_log_le_bound
-- name    : GlobalTheory.extNorm_eq_nat_log_le_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:33:53.809684+00:00
-- url     : https://prove2.me/theorems/8608c5c9-26f3-5e90-a3cb-7bca2c68f34a
-- title:
--   Global Theory: ext Norm eq nat log le bound
-- statement:
--   The Global Theory construction uses the ext Norm eq nat log le bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PairingNormalisingConstantLogLeBound.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PairingNormalisingConstantLogLeBound.lean#L17-L44

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockNormExtremalVectorEqBoundedNatStatement
import Definitions.hex_44.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogFactorialPowMulFactorialPowLeStatement
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PairingNormalisingConstantLogLeBound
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
open GlobalTheory

theorem GlobalTheory.extNorm_eq_nat_log_le_bound : ∀ (K : Type) [Field K] [StarRing K] [CharZero K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (R : ℝ), 1 ≤ R → SpreadLe lam R → ∃ s : ℕ, 0 < s ∧ extNorm K lam = (s : K) ∧ Real.log s ≤ bound (Fintype.card ι) n R := by sorry
