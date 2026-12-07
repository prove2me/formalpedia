-- Prove2me | Theorems.hex_a1.hex_d9.Thm_GlobalTheory_GoodMetric_ChernSpan_ptr_tensor
-- name    : GlobalTheory.GoodMetric.ChernSpan.ptr_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:57.614386+00:00
-- url     : https://prove2.me/theorems/a1d9eaa5-6f18-57e2-a7c9-cbbf3ebd1ce7
-- title:
--   Chern Span: ptr tensor
-- statement:
--   The Chern Span construction uses the ptr tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerListProductMemChernCoefficientRealSpan.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerListProductMemChernCoefficientRealSpan.lean#L52-L57

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevNegFinSumBlockDiagonalMatrixStatement
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieDirectSumStatement
import Definitions.hex_d0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieTensorProductStatement
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEqSumSmulCoeffCharpolyRevPowStatement
import Definitions.hex_f6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepCombinationPurePowerTraceStatement
import Definitions.hex_f4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowFinProdKroneckerAddBinomialStatement
import Definitions.hex_6d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerListProductMemChernCoefficientRealSpan
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan
variable {ι : Type} [Fintype ι] {m : ι → ℕ}

theorem GlobalTheory.GoodMetric.ChernSpan.ptr_tensor (ρ σ : PolyRep m) (N : ℕ) {S : Type} [CommRing S] (A : Mat m S) :
    (ρ.tensor σ).ptr N A =
      ∑ a ∈ Finset.range (N + 1), (N.choose a : S) * ρ.ptr a A * σ.ptr (N - a) A := by sorry
