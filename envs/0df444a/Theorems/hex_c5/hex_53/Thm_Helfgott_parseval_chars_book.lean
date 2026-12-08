-- Prove2me | Theorems.hex_c5.hex_53.Thm_Helfgott_parseval_chars_book
-- name    : Helfgott.parseval_chars_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T08:23:50.699479+00:00
-- url     : https://prove2.me/theorems/c55345a0-936f-5d4a-ad6a-51f9dc58d139
-- title:
--   Parseval identity for Dirichlet characters mod q (book form)
-- statement:
--   模 q 的 Dirichlet 特征版本的 Parseval 恒等式：对任意 F : ZMod q → ℂ，Σ_{ψ mod q} |Σ_{b mod q} ψ(b)F(b)|² = φ(q) · Σ_{b ∈ (Z/q)⁎} |F(b)|²。取 F(b) = expSum(a)(b/q+β) 即得 Bombieri 恒等式的第一步：单位群上的求和可以用全部特征的 |S_ψ|² 来表示。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/Bombieri.lean, theorem parseval_chars (line 30)

import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem parseval_chars_book {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    ∑ ψ : DirichletCharacter ℂ q, ‖∑ b : ZMod q, ψ b * F b‖ ^ 2 = (q.totient : ℝ) * ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖F b‖ ^ 2 := by
  sorry

end Helfgott
