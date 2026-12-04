-- Prove2me | Theorems.hex_81.hex_1e.Thm_GlobalTheory_HoweTrivial_chain_bound_of_finiteLength
-- name    : GlobalTheory.HoweTrivial.chain_bound_of_finiteLength
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:56:52.403396+00:00
-- url     : https://prove2.me/theorems/811e99dd-f870-5e07-955d-f05bd98dac8e
-- title:
--   Howe Trivial: chain bound of finite Length
-- statement:
--   The Howe Trivial construction uses the chain bound of finite Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainBoundedAndSupProper.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainBoundedAndSupProper.lean#L11-L21

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_49.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainBoundedAndSupProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweTrivial

theorem GlobalTheory.HoweTrivial.chain_bound_of_finiteLength {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule R M), StrictMono N → m ≤ L := by sorry
