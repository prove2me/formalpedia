-- Prove2me | Theorems.hex_86.hex_c1.Thm_GlobalTheory_T_adicIntegralTensorBasis_of_trace_mem_eventually
-- name    : GlobalTheory.T.adicIntegralTensorBasis_of_trace_mem_eventually
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:21.918697+00:00
-- url     : https://prove2.me/theorems/86c1dff2-e7cd-58f0-844b-ee70a457c167
-- title:
--   T: adic Integral Tensor Basis of trace mem eventually
-- statement:
--   The T construction uses the adic Integral Tensor Basis of trace mem eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicIntegralTensorBasisOfTraceMemEventuallyStatement.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicIntegralTensorBasisOfTraceMemEventuallyStatement.lean#L11-L16

import Mathlib
import Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisOfTraceMemEventually
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_bb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsIntegralConj
import Definitions.hex_1e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscrMulMemOfIsIntegral
import Definitions.hex_f7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisOfTraceMemEventuallyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adicIntegralTensorBasis_of_trace_mem_eventually : ∀ (L : Type) [Field L] [NumberField L] (κ : Type) (bL : Module.Basis κ ℚ L),
    ∃ S : Finset (HeightOneSpectrum ℤ), ∀ v ∉ S, ∀ E : v.adicCompletion ℚ ⊗[ℚ] L,
      (∀ i, Algebra.trace (v.adicCompletion ℚ) (v.adicCompletion ℚ ⊗[ℚ] L)
          (E * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] bL i)) ∈ v.adicCompletionIntegers ℚ) →
        IsIntB v bL E := by sorry
