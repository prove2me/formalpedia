-- Prove2me | Theorems.hex_71.hex_3d.Thm_GlobalTheory_AdicSpan_exists_int_smul_mem_adicCompletionIntegers_of_elt
-- name    : GlobalTheory.AdicSpan.exists_int_smul_mem_adicCompletionIntegers_of_elt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:07:00.224044+00:00
-- url     : https://prove2.me/theorems/713d19e5-d356-5b4b-bf7c-d96412261742
-- title:
--   Adic Span: exists int smul mem adic Completion Integers of elt
-- statement:
--   The Adic Span construction uses the exists int smul mem adic Completion Integers of elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntSmulIsAdicIntegralInTensorBasis.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntSmulIsAdicIntegralInTensorBasis.lean#L9-L14

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_a6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulIsAdicIntegralInTensorBasis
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
open GlobalTheory GlobalTheory.AdicSpan

theorem GlobalTheory.AdicSpan.exists_int_smul_mem_adicCompletionIntegers_of_elt (v : HeightOneSpectrum ℤ) (a : v.adicCompletion ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ (d : v.adicCompletion ℚ) * a ∈ v.adicCompletionIntegers ℚ := by sorry
