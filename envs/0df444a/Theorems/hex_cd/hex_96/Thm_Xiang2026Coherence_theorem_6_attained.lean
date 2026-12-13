-- Prove2me | Theorems.hex_cd.hex_96.Thm_Xiang2026Coherence_theorem_6_attained
-- name    : Xiang2026Coherence.theorem_6_attained
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:06.847108+00:00
-- url     : https://prove2.me/theorems/cd9619ae-f1de-5ab6-aadd-73e1ec6e366a
-- title:
--   Theorem 6: the ceiling is attained
-- statement:
--   For n >= 1, m >= 1 there is a mixture of m product branches whose witness equals (1/2)(1 - 1/min(m, 2^{n-1})).
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Theorem 6, attainment

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem theorem_6_attained (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (γ : Fin m → ℝ) (x : Fin m → Fin n → ℝ), (∀ j, 0 ≤ γ j) ∧ ∑ j, γ j = 1 ∧
      (∀ j i, 0 ≤ x j i ∧ x j i ≤ 1) ∧
      C n (mixDist γ x) = (1 / 2) * (1 - 1 / (min m (2 ^ (n - 1)) : ℕ)) := by
  sorry

end Xiang2026Coherence
