-- Prove2me | Theorems.hex_cd.hex_9b.Thm_Helfgott_norm_Schar_le_book
-- name    : Helfgott.norm_Schar_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T05:14:33.303581+00:00
-- url     : https://prove2.me/theorems/cd9bb59a-c65d-51c7-8e29-33e34586571a
-- title:
--   The character-twisted exponential sum is bounded by the l1 norm of the coefficients
-- statement:
--   For a Dirichlet character $\psi$ modulo $q$, coefficients $a$ with $\sum_n|a_n|<\infty$, and any real $\beta$, the twisted sum $S_\psi(\beta)=\sum_n a_n\psi(n)e(n\beta)$ satisfies $|S_\psi(\beta)|\le\sum_n|a_n|$. It follows from $|\psi(n)|\le1$ and $|e(n\beta)|=1$, hence from the triangle inequality for summable families.
-- source:
--   TernaryGoldbach/MinorArcs/Bombieri.lean: Schar (basic l1 bound)

import Mathlib
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem norm_Schar_le_book {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ)
    (ha : Summable fun n => ‖a n‖) :
    ‖Schar ψ a β‖ ≤ ∑' n, ‖a n‖ := by sorry

end Helfgott
