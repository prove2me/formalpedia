-- Prove2me | Theorems.hex_80.hex_43.Thm_Sabau2026_conjecture_if_false
-- name    : Sabau2026.conjecture_if_false
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:35:51.23767+00:00
-- url     : https://prove2.me/theorems/8043630f-f187-5521-b869-3abb78c6ad24
-- title:
--   The 'if' direction of the Nozari-Cortés conjecture is false
-- statement:
--   It is not true that for every $n$ and every $W$ satisfying Assumption 1 with $-I+W$ totally Hurwitz, for every input $d$ the network has a unique equilibrium relative to which it is GES.
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Section 1 and Theorem 1; Nozari and Cortés, Conjecture IV.10

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

namespace Sabau2026

theorem conjecture_if_false :
    ¬ ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ), Assumption1 W → TotallyHurwitz (-1 + W) →
      ∀ d : Fin n → ℝ, ∃! xs : Fin n → ℝ, IsEquilibrium W d xs ∧ IsGES W d xs := by sorry

end Sabau2026
