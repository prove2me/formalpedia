-- Prove2me | Theorems.hex_b7.hex_57.Thm_ExtremalForrelation_Nonadaptive_orth_basics
-- name    : ExtremalForrelation.Nonadaptive.orth_basics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:49:21.935987+00:00
-- url     : https://prove2.me/theorems/b757663d-2175-50e5-9ddc-b4c73643f974
-- title:
--   Orthogonal complements and coset counts for the binary pairing on $\mathbb F_2^n$
-- statement:
--   Let $W$ be a subspace of $\mathbb F_2^n$ and let $W^\perp=\{y:\langle x,y\rangle=0\text{ for all }x\in W\}$ be its orthogonal complement for the pairing $\langle x,y\rangle=\sum_k x_ky_k\in\mathbb F_2$. Then
--
--   1. $\dim W^\perp=n-\dim W$;
--   2. $(W^\perp)^\perp=W$;
--   3. $|W|=2^{\dim W}$;
--   4. $W$ has exactly $2^{n-\dim W}$ cosets, i.e. $|\mathbb F_2^n/W|=2^{n-\dim W}$.
--
--   The pairing is not an inner product (nonzero vectors can be orthogonal to themselves), but it is a nondegenerate symmetric bilinear form, which is all these facts need. They are used throughout the paper: for an $m$-dimensional $K$ with $m=n/2$, both $K$ and $K^\perp$ are $m$-dimensional and each has $M=2^m$ cosets.
-- source:
--   Clément Canonne, Kenny Chen, Julian Mestre, The Quantumly Fast and the Classically Forrious, STOC 2027 submission #61 (October 2026), p. 8 (after Definition 5: the cosets of V partition F_2^n into 2^n/|V| sets) and proof of Lemma 3, item 3, p. 9 ((K^⊥)^⊥ = K, dim K^⊥ = n − m). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/61.pdf

import Mathlib
import Definitions.hex_8e.hex_be.Def_ExtremalForrelation_Nonadaptive_Basic

open Classical

namespace ExtremalForrelation.Nonadaptive

theorem orth_basics {n : ℕ} (W : Submodule (ZMod 2) (V n)) :
    Module.finrank (ZMod 2) (orth W) = n - Module.finrank (ZMod 2) W ∧ orth (orth W) = W ∧
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W ∧
    Nat.card (V n ⧸ W) = 2 ^ (n - Module.finrank (ZMod 2) W) := by sorry

end ExtremalForrelation.Nonadaptive
