-- Prove2me | Theorems.hex_b8.hex_a0.Thm_Hsu2026_lemma1
-- name    : Hsu2026.lemma1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:19:01.793965+00:00
-- url     : https://prove2.me/theorems/b8a0ebeb-6563-5cf3-83f2-1ca4a386ef14
-- title:
--   Lemma 1: cross-Sarymsakov products overlap within n - 1 steps
-- statement:
--   If K is a cross-Sarymsakov family of n x n stochastic matrices with n >= 2, then for arbitrary A_0, ..., A_{n-2} and B_0, ..., B_{n-2} in K, every row of A_0 ... A_{n-2} and every row of B_0 ... B_{n-2} have a common positive column.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Lemma 1

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem lemma1 {n : ℕ} (hn : 2 ≤ n) (K : Set (Mat n)) (hK : IsCrossSarymsakov K)
    (As Bs : Fin (n - 1) → Mat n) (hA : ∀ t, As t ∈ K) (hB : ∀ t, Bs t ∈ K) (i j : Fin n) :
    ∃ l, 0 < (List.ofFn As).prod i l ∧ 0 < (List.ofFn Bs).prod j l := by sorry

end Hsu2026
