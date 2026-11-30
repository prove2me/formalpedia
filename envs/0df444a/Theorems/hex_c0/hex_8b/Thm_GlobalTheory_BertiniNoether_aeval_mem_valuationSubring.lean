-- Prove2me | Theorems.hex_c0.hex_8b.Thm_GlobalTheory_BertiniNoether_aeval_mem_valuationSubring
-- name    : GlobalTheory.BertiniNoether.aeval_mem_valuationSubring
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:41:37.415129+00:00
-- url     : https://prove2.me/theorems/c08b16ba-9bd6-4783-914a-e3d8aa538f53
-- title:
--   Bertini Noether: aeval mem valuation Subring
-- statement:
--   The Bertini Noether construction uses the aeval mem valuation Subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubringLeOfResidueIndependent.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubringLeOfResidueIndependent.lean#L8-L14

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringLeOfResidueIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.BertiniNoether

theorem GlobalTheory.BertiniNoether.aeval_mem_valuationSubring {F : Type} [Field F] {L : Type} [Field L] [Algebra F L] {t : L}
    {V : ValuationSubring F} {W : ValuationSubring L} (h : ∀ a : F, algebraMap F L a ∈ W ↔ a ∈ V)
    (ht : t ∈ W) (P : Polynomial F) (hP : ∀ i, P.coeff i ∈ V) : Polynomial.aeval t P ∈ W := by sorry
