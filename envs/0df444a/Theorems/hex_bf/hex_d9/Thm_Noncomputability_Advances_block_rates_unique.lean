-- Prove2me | Theorems.hex_bf.hex_d9.Thm_Noncomputability_Advances_block_rates_unique
-- name    : Noncomputability.Advances.block_rates_unique
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:16:24.135978+00:00
-- url     : https://prove2.me/theorems/bfd94b6b-9866-5b1d-a73b-5ea62f4dfa6f
-- title:
--   The Choi description fixes all four block rates and the uniform promise
-- statement:
--   Suppose two channels $T,U$ have the same real rational Choi description, including the input and output dimensions. For $n\ge1$ let $q_n,p_n,c_n$ denote optimized coherent, private and Holevo information per use, and let $h_n$ denote minimum output entropy per use.
--
--   At every length,
--
--   $$
--   (q_n,p_n,c_n,h_n)(T)=(q_n,p_n,c_n,h_n)(U).
--   $$
--
--   For every real $\delta$, the condition $c_n-q_n\le\delta$ at all positive lengths holds for $T$ if and only if it holds for $U$. Thus the promise is intrinsic to the matrix data even if the environment dimensions differ.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, channel model and Theorem 1, lines 102–162.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.block_rates_unique {s : MatrixCode} {T U : Channel}
    (hT : Encodes s T) (hU : Encodes s U) :
    (∀ n, T.q n = U.q n ∧ T.p n = U.p n ∧ T.c n = U.c n ∧ T.h n = U.h n) ∧
    ∀ δ : ℝ, CloseRates δ T ↔ CloseRates δ U := by sorry
