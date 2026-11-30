-- Prove2me | Theorems.hex_7b.hex_10.Thm_BlockTranscript_many_positive_transcripts_with_sublinear_queries
-- name    : BlockTranscript.many_positive_transcripts_with_sublinear_queries
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:30:39.12018+00:00
-- url     : https://prove2.me/theorems/7b10a18d-a859-54f8-a78d-9a3f0cc027cc
-- title:
--   Sublinear queries to a sparse layered set can have nearly 2ⁿ all-positive transcripts
-- statement:
--   There is a single layered zero-prefix target, with at most 2^(n^ε) words at length n eventually for each ε>0, and a nonadaptive procedure using o(n) queries. For w=floor(log₂(n)²), every query is positive and there are exactly 2^(w floor(n/w)) distinct ordered transcripts, with exponent strictly greater than n−w for all sufficiently large n.
-- source:
--   Formalized research result, inventory entry P04-03.

import Definitions.hex_03.hex_b1.Def_B66P0403
open BlockTranscript Filter

theorem BlockTranscript.many_positive_transcripts_with_sublinear_queries : (∀ e : ℝ, 0<e → ∀ᶠ n : ℕ in Filter.atTop, (BlockTranscript.width n : ℝ) ≤ (n:ℝ)^e) ∧ (∀ K : ℕ, ∀ᶠ n : ℕ in Filter.atTop, K*(n/BlockTranscript.width n) ≤ n) ∧ (∀ᶠ n : ℕ in Filter.atTop, let w := BlockTranscript.width n; 0<w ∧ w≤n ∧ n-w < n/w*w ∧ (BlockTranscript.target n w).card=2^w ∧ (BlockTranscript.transcripts n w).card=2^(n/w*w) ∧ ∀ (x : BlockTranscript.Word n) j, BlockTranscript.transcript (w:=w) x j ∈ BlockTranscript.target n w) := by sorry
