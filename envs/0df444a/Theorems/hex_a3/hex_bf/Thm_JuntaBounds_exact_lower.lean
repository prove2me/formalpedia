-- Prove2me | Theorems.hex_a3.hex_bf.Thm_JuntaBounds_exact_lower
-- name    : JuntaBounds.exact_lower
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:36:10.490993+00:00
-- url     : https://prove2.me/theorems/a3bf35fa-eff2-54c0-b23d-a0b8f9f4adaf
-- title:
--   EXACT · Matching adversary lower bound
-- statement:
--   There is an absolute $c>0$ such that for every fixed $1\le\ell\le k/2$ and all sufficiently large $n$, a normalized adversary witness has norm at least $c(\ell^{1/4}+\sqrt{k/\ell})$. This states the paper’s limiting lower bound through eventual finite witnesses, allowing the dimension cutoff to depend on $k,\ell$.
-- source:
--   A Tight Adversary Lower Bound for Learning EXACTℓ Junta (exact_proof-9.pdf), abstract and §§1–3

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.exact_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ k l : ℕ, 1 ≤ l → 2*l ≤ k →
      ∃ N : ℕ, k ≤ N ∧ ∀ n : ℕ, N ≤ n →
        certifies (exactAnswer (n:=n) (k:=k) l) (c * exactRate k l) := by sorry
