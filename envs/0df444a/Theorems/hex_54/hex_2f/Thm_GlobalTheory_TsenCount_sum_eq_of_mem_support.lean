-- Prove2me | Theorems.hex_54.hex_2f.Thm_GlobalTheory_TsenCount_sum_eq_of_mem_support
-- name    : GlobalTheory.TsenCount.sum_eq_of_mem_support
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:29.055823+00:00
-- url     : https://prove2.me/theorems/542fe132-df6c-4e46-b8d0-96f63484f629
-- title:
--   Tsen Count: sum eq of mem support
-- statement:
--   The Tsen Count construction uses the sum eq of mem support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L46-L50

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]

theorem GlobalTheory.TsenCount.sum_eq_of_mem_support {n d : ℕ} {R : Type} [CommRing R] {f : MvPolynomial (Fin n) R}
    (hf : f.IsHomogeneous d) {s : Fin n →₀ ℕ} (hs : s ∈ f.support) : ∑ i, s i = d := by sorry
