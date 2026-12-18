-- Prove2me | Theorems.hex_49.hex_30.Thm_QMAQCMASpecForr_claim_7_5
-- name    : QMAQCMASpecForr.claim_7_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:30.054302+00:00
-- url     : https://prove2.me/theorems/49304983-ee3f-5e67-9112-636eb3de2f48
-- title:
--   Claim 7.5 (proof of Lemma 7.3) (p. 33): a random ℓ-multiset is good except with probability ℓ⁶/2^n
-- statement:
--   Except with probability $\ell^6/2^n$ over a multiset $S=\{s_1,\dots,s_\ell\}$ of independent uniform elements of $\{0,1\}^n$, $S$ is good: for $k=1,2,3$ the only identities $s_{i_1}\oplus\cdots\oplus s_{i_{2k}}=0^n$ that hold are the trivial ones (every index with even multiplicity).
--
--   Differences from the source:
--   - encoding: multiset S = {s_1,...,s_l} and probabilities over Strong → l-tuple s (distinct elements elems s) and finite sums of the explicit probability weights; reason: Definition 7.2(a) samples the s_i independently; Section 5.3 applies set operations to distinct elements
-- source:
--   arXiv:2511.09551v2, Claim 7.5 (proof of Lemma 7.3), p. 33

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 7.5** (proof of Lemma 7.3; arXiv:2511.09551v2, p. 33). Except with probability
`ℓ⁶/2^n` over a uniformly random multiset `S` of size `ℓ`, `S` is good. -/
theorem claim_7_5 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    sProb (fun s : Fin ℓ → Cube n => ¬ IsGood s) ≤ (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n := by sorry

end QMAQCMASpecForr
