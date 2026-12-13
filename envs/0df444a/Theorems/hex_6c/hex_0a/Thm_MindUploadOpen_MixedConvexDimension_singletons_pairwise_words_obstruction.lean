-- Prove2me | Theorems.hex_6c.hex_0a.Thm_MindUploadOpen_MixedConvexDimension_singletons_pairwise_words_obstruction
-- name    : MindUploadOpen.MixedConvexDimension.singletons_pairwise_words_obstruction
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:25:14.038551+00:00
-- url     : https://prove2.me/theorems/6c0ad7e6-f190-597f-afc6-ad46a7df84b8
-- title:
--   Known result 2.2: a dimension lower bound from singleton activity and three pairwise activity patterns
-- statement:
--   If a code contains the singleton activity patterns of three distinct cells and three patterns each containing two of the cells and not the remaining one, then the minimal dimension of a general convex realization exists and is greater than 1.
-- source:
--   Neha Gupta and Suhith K N, Neural Codes and Neural ring endomorphisms, arXiv:2106.06565v3, 20 September 2023, https://arxiv.org/html/2106.06565v3 . Proposition 2.2. Each pairwise codeword may include other neurons, but excludes the third designated neuron. The three singleton codewords are exact singletons. Existence of a finite-dimensional convex realization follows from Franke–Muthiah, Theorem 1.

import Definitions.hex_37.hex_f2.Def_MOP_MixedConvexDimension

noncomputable section
open MindUploadOpen.MixedConvexDimension

theorem MindUploadOpen.MixedConvexDimension.singletons_pairwise_words_obstruction
    (n : ℕ) (C : Code n) (i j k : Fin n)
    (σij σik σjk : Finset (Fin n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : {i} ∈ C) (hj : {j} ∈ C) (hk : {k} ∈ C)
    (hσij : σij ∈ C) (hσik : σik ∈ C) (hσjk : σjk ∈ C)
    (hij_i : i ∈ σij) (hij_j : j ∈ σij) (hij_k : k ∉ σij)
    (hik_i : i ∈ σik) (hik_k : k ∈ σik) (hik_j : j ∉ σik)
    (hjk_j : j ∈ σjk) (hjk_k : k ∈ σjk) (hjk_i : i ∉ σjk) :
    ∃ d : ℕ, 1 < d ∧ MinimalConvexDimension n C d := by
  sorry
