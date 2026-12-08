-- Prove2me | Theorems.hex_a2.hex_b0.Thm_Helfgott_sum_char_mul_S_book
-- name    : Helfgott.sum_char_mul_S_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T06:16:46.310403+00:00
-- url     : https://prove2.me/theorems/a2b0f594-1e68-5ab7-8a86-796e983ce60d
-- title:
--   Character twist of the exponential sum: a Gaussian sum times the twisted sum
-- statement:
--   Let $\psi$ be a Dirichlet character modulo $q\ge 1$, let $a_n$ be supported on integers coprime to $q$ and satisfy $\sum_n|a_n|<\infty$, and let $S(\alpha)=\sum_n a_n e(n\alpha)$. Then for every real $\beta$, $\sum_{b\bmod q}\psi(b)\,S(b/q+\beta)=\tau(\psi)\,S_{\psi^{-1}}(\beta)$, where $\tau(\psi)=\sum_{b\bmod q}\psi(b)e(b/q)$ is the Gaussian sum.
-- source:
--   TernaryGoldbach/MinorArcs/Bombieri.lean: sum_char_mul_S

import Mathlib
import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem sum_char_mul_S_book {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    (∑ b : ZMod q, ψ b * expSum a (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ)))
      = gaussSum ψ ZMod.stdAddChar * Schar ψ⁻¹ a β := by sorry

end Helfgott
