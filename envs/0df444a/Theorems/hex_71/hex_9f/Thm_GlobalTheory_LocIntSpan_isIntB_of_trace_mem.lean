-- Prove2me | Theorems.hex_71.hex_9f.Thm_GlobalTheory_LocIntSpan_isIntB_of_trace_mem
-- name    : GlobalTheory.LocIntSpan.isIntB_of_trace_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:15:01.764636+00:00
-- url     : https://prove2.me/theorems/719f79ff-ec3e-5829-a81f-1add225a7b82
-- title:
--   Loc Int Span: is Int B of trace mem
-- statement:
--   The Loc Int Span construction uses the is Int B of trace mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicIntegralTensorBasisOfTraceMemEventually.lean#L13-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicIntegralTensorBasisOfTraceMemEventually.lean#L13-L59

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_bb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsIntegralConj
import Definitions.hex_1e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscrMulMemOfIsIntegral
import Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisOfTraceMemEventually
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
noncomputable section
open GlobalTheory GlobalTheory.LocIntSpan

theorem GlobalTheory.LocIntSpan.isIntB_of_trace_mem :
    ∀ (L : Type) [Field L] [NumberField L] (κ : Type) (bL : Module.Basis κ ℚ L),
    ∃ S : Finset (HeightOneSpectrum ℤ), ∀ v ∉ S, ∀ E : v.adicCompletion ℚ ⊗[ℚ] L,
      (∀ i, Algebra.trace (v.adicCompletion ℚ) (v.adicCompletion ℚ ⊗[ℚ] L)
          (E * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] bL i)) ∈ v.adicCompletionIntegers ℚ) →
        IsIntB v bL E := by sorry
