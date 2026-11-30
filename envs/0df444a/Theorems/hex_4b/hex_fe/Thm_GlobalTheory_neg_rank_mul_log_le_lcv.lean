-- Prove2me | Theorems.hex_4b.hex_fe.Thm_GlobalTheory_neg_rank_mul_log_le_lcv
-- name    : GlobalTheory.neg_rank_mul_log_le_lcv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:39.633647+00:00
-- url     : https://prove2.me/theorems/4bfe685f-3d5e-5077-9645-64f8f4516276
-- title:
--   Global Theory: neg rank mul log le lcv
-- statement:
--   The Global Theory construction uses the neg rank mul log le lcv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NegRankMulLogLeLogCovolumeHermitian.lean#L68-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NegRankMulLogLeLogCovolumeHermitian.lean#L68-L132

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_1c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PosDefExistsFrame
import Definitions.hex_b1.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EmbGramDetConjugate
import Definitions.hex_33.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecInjectiveMapOfLinearIndependent
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegLogLeLcvOfIntegralForm
import Definitions.hex_d4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegRankMulLogLeLogCovolumeHermitian
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.LcvSub

theorem GlobalTheory.neg_rank_mul_log_le_lcv : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (v₀ : InfinitePlace K), IsConjAt v₀ → ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) K) (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ), IsRatHerm (cmMax K) H X → ∀ (s : ℕ), 0 < s → ∀ L : Submodule (𝓞 K) (Fin d → K), L.FG → (∀ x ∈ L, ∀ y ∈ L, (s : K) * (star x ⬝ᵥ H *ᵥ y) ∈ (algebraMap (𝓞 K) K).range) → -((Formalism.HN.rkK L : ℝ) * Real.log s) ≤ lcv X L := by sorry
