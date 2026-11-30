-- Prove2me | Theorems.hex_92.hex_43.Thm_GlobalTheory_iterate_derivation_mul_antidiagonal
-- name    : GlobalTheory.iterate_derivation_mul_antidiagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:37.568853+00:00
-- url     : https://prove2.me/theorems/92431e50-50e3-5ae2-831c-6f59b68a6b7e
-- title:
--   Global Theory: iterate derivation mul antidiagonal
-- statement:
--   The Global Theory construction uses the iterate derivation mul antidiagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IterateDerivativeFunMulSubstLeibniz.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IterateDerivativeFunMulSubstLeibniz.lean#L7-L24

import Mathlib
import Definitions.hex_20.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IterateDerivativeFunMulSubstLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.iterate_derivation_mul_antidiagonal {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (a b : S) (n : ℕ) :
    (⇑D)^[n] (a * b) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) := by sorry
