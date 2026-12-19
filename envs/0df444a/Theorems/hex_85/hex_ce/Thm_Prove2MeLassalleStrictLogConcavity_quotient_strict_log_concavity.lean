-- Prove2me | Theorems.hex_85.hex_ce.Thm_Prove2MeLassalleStrictLogConcavity_quotient_strict_log_concavity
-- name    : Prove2MeLassalleStrictLogConcavity.quotient_strict_log_concavity
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T17:31:38.080334+00:00
-- url     : https://prove2.me/theorems/85ce04e2-b674-5039-9454-319fea423c9d
-- title:
--   Strict log-concavity of the Catalan-quotient rows L(a,2k-a)
-- statement:
--   Let $U_0=1$ and, for $m\ge1$, $\sum_{i=0}^{m}\binom{2m}{2i}(-1)^iC_iU_{2m-2i}=0$ (so $\sum_m U_m z^m/m!=1/F(z)$ with $F(z)=\sum_{m\ge0}(-1)^mC_m z^{2m}/(2m)!$, $C_m$ the Catalan numbers; odd-index values are irrelevant), and put $$L(a,b)=\sum_{i,l\ge0}\binom{a}{2i}\binom{b}{2l}(-1)^{i+l}C_iC_l\,U_{a+b-2i-2l},$$ i.e. $\sum_{a,b}L(a,b)\frac{x^ay^b}{a!\,b!}=\frac{F(x)F(y)}{F(x+y)}$. Then for every $k\ge0$ and $2\le j\le 2k$ $$L(j-2,\,2k+2-j)\,L(j,\,2k-j)<L(j-1,\,2k+1-j)^2.$$ (Proof route: Bessel principal-pole asymptotics $F(x)=J_1(2\sqrt x)/\sqrt x$ plus an exact interval certificate for $k\ge54$ and exact integer checks for $k\le53$.)
-- source:
--   Defant, Engen, Miller, Stack-sorting, set partitions, and Lassalle's sequence, J. Combin. Theory Ser. A 175 (2020), arXiv:1809.01340, Conjecture 7.1; Singhal arXiv:2008.08222, Prop. 2.1 (crossing-graph / exponential generating function F(x)F(y)/F(x+y)); proof sketch: github.com/1337isnot1337/solved-conjectures results/defant-engen-miller-lassalle/PROOF.md

import Definitions.hex_f3.hex_d7.Def_Prove2MeLassalleStrictLogConcavity

open Prove2MeLassalleStrictLogConcavity

open scoped BigOperators

theorem Prove2MeLassalleStrictLogConcavity.quotient_strict_log_concavity (U : ℕ → ℤ) (L : ℕ → ℕ → ℤ)
    (hU0 : U 0 = 1)
    (hU : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.range (m + 1),
      (Nat.choose (2 * m) (2 * i) : ℤ) * (-1) ^ i * (catalan i : ℤ) * U (2 * m - 2 * i) = 0)
    (hL : ∀ a b : ℕ, L a b = ∑ i ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
      (Nat.choose a (2 * i) : ℤ) * (Nat.choose b (2 * l) : ℤ) * (-1) ^ (i + l) *
        (catalan i : ℤ) * (catalan l : ℤ) * U (a + b - 2 * i - 2 * l))
    (k j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 2 * k) :
    L (j - 2) (2 * k + 2 - j) * L j (2 * k - j) < (L (j - 1) (2 * k + 1 - j)) ^ 2 := by sorry
