-- Prove2me | Theorems.hex_67.hex_12.Thm_LyuNegativity_lemma_1_block_sum
-- name    : LyuNegativity.lemma_1_block_sum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T17:55:14.947622+00:00
-- url     : https://prove2.me/theorems/6712b54f-88cc-5e61-9b9b-ba88966376d2
-- title:
--   Lemma 1 (a): block sum bound
-- statement:
--   If $0\le P\le I$ on $A\otimes B$ and $P_{lk}=(\langle l|\otimes I)P(|k\rangle\otimes I)$ denote its blocks, then $\sum_{k\ne l}P_{lk}P_{kl}\le P_{ll}$ for every $l$ (Loewner order).
-- source:
--   L. Lyu, Quantum Negativity Is Monogamous, arXiv:2611.40361v1 (30 Nov 2026), https://arxiv.org/abs/2611.40361 p. 2, proof of Lemma 1, step (a)

import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
import Mathlib

open Matrix Finset
open scoped ComplexOrder

namespace LyuNegativity
theorem lemma_1_block_sum {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (P : Matrix (a × b) (a × b) ℂ) (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) (l : a) :
    (blk P l l - ∑ k ∈ univ.erase l, blk P l k * blk P k l).PosSemidef := by sorry
end LyuNegativity
