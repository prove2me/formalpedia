-- Prove2me | Theorems.hex_92.hex_1b.Thm_Miyadera2026_simple_roots
-- name    : Miyadera2026.simple_roots
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:34:05.533076+00:00
-- url     : https://prove2.me/theorems/921b77e0-e535-5b6d-9958-bac8ff5a22ec
-- title:
--   Lemma 7.3: simple eigenvalues
-- statement:
--   For $s\in\mathbb C$, $x^4-x^2-sx-1$ has a multiple root iff $-27s^4+148s^2-400=0$; and this expression is nonzero at $s=2\cos w$ whenever $|\operatorname{Im}w|<0.564$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Lemma 7.3

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem simple_roots :
    (∀ s : ℂ, (∃ x : ℂ, x ^ 4 - x ^ 2 - s * x - 1 = 0 ∧ 4 * x ^ 3 - 2 * x - s = 0) ↔
      -27 * s ^ 4 + 148 * s ^ 2 - 400 = 0) ∧
    ∀ w : ℂ, |w.im| < 0.564 → -27 * (2 * Complex.cos w) ^ 4 + 148 * (2 * Complex.cos w) ^ 2 - 400 ≠ 0 := by sorry

end Miyadera2026
