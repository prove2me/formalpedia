-- Prove2me | Theorems.hex_6c.hex_63.Thm_CatalanHashing_Dynamic_exact_low_load_answers
-- name    : CatalanHashing.Dynamic.exact_low_load_answers
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T16:27:57.651887+00:00
-- url     : https://prove2.me/theorems/6c6372bd-a21f-531e-8adc-e321110a6dd1
-- title:
--   Correctness of the three-lane machine with validated backup reads
-- statement:
--   Let a window of threshold $T$ use three cyclic arrays of $G=2^K$ rows, where $64T\leq G\leq N$. Each word has $w$ bits and $2^w\geq N^{64}$. Give each size class $j$ an initial dyadic allocation $2^{-d_j}$, with total allocation at most $1/8$, and fix a rate-one-half word erasure code. For every valid operation sequence and every choice of the hash oracle, full evaluation of the specified three-lane machine answers every hypothetical query with the insertion dictionary's current answer, returns the previous entry when deleting, and completes every ordinary operation. The machine's instructions and reset schedule are fixed in the definition. Every recovered backup passes through the same key comparison and update continuation as a recovered primary.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, §§5–6 and Appendix C. https://arxiv.org/html/2611.05235v1#A3

import Definitions.hex_f5.hex_d7.Def_CatalanHashing_Dynamic_ExactLookupMachine
open MeasureTheory
open scoped NNReal ENNReal Classical

namespace CatalanHashing.Dynamic
open BufferAction LowLoadTrace

/-- Exact lookups, deletions, and completed ordinary operations for the concrete three-lane machine. -/
theorem exact_low_load_answers (N K T w : ℕ) (hT : 0<T) (groups : 64*T ≤ 2^K) (fits : 2^K ≤ N)
    (width : N^64 ≤ 2^w) (base : ℕ → ℕ)
    (density : ∀ I : Finset ℕ, ∑ i ∈ I, (1:ℝ)/2^(base i) ≤ 1/8)
    (code : Codebook w) (good : GoodCode code) (ε : ℝ) (he : 0<ε) (half : ε<1/2)
    (σ : List (Op w)) (valid : Valid N ε σ) :
    ∀ ω : Omega w, ∀ i : Fin σ.length, ExactLookup.validExact (G:=2^K) code N K T base σ ω i := by sorry

end CatalanHashing.Dynamic
