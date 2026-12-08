-- Prove2me | Theorems.hex_c1.hex_3d.Thm_AutLimits_proposition_13
-- name    : AutLimits.proposition_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:16:41.812491+00:00
-- url     : https://prove2.me/theorems/c13d1731-c2f7-56c6-bcae-8b6525b0fb0a
-- title:
--   Proposition 13 (p. 81) — Forbidden prime factors
-- statement:
--   **Proposition 13** (arXiv:2609.19250v1, p. 81). For every k ≥ 2, the set of primes dividing |Sp(2k,F2)| but not |GL(k,F2)| is {p odd prime : ord_p(2) is even and k < ord_p(2) ≤ 2k}; for k = 1 it is that set together with 2 (= {2, 3}); for k = 1..8 the sets are {2,3}, {5}, {5}, {17}, {11,17}, {11,13,17}, {11,13,17,43}, {11,13,43,257} (Table VII); and for every k ≥ 2 the set contains a prime p ≥ 5.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: π(|Sp(2k,F₂)|) \ π(|GL(k,F₂)|), Table VII → the set of primes dividing Nat.card (Sp (Fin k)) but not Nat.card (GLk k), for k ≥ 2 and k = 1 separately and for k = 1..8 explicitly; reason: same sets
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 13, p. 81

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic
import Definitions.hex_ed.hex_26.Def_AutLimits_Polynomials

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 13** (forbidden prime factors; arXiv:2609.19250v1, p. 81). The primes dividing
`|Sp(2k, F₂)|` but not `|GL(k, F₂)|` are `{p odd prime : ord_p(2) even, k < ord_p(2) ≤ 2k}` (C50),
except that for `k = 1` the prime `2` is also included. For `1 ≤ k ≤ 8` these sets are those of
Table VII: `{2, 3}`, `{5}`, `{5}`, `{17}`, `{11, 17}`, `{11, 13, 17}`, `{11, 13, 17, 43}`,
`{11, 13, 43, 257}`; and for every `k ≥ 2` the set contains a prime `p ≥ 5`. -/
theorem proposition_13 :
    (∀ k : ℕ, 2 ≤ k →
      {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin k)) ∧ ¬ p ∣ Nat.card (GLk k)} =
        {p : ℕ | p.Prime ∧ Odd p ∧ Even (ord2 p) ∧ k < ord2 p ∧ ord2 p ≤ 2 * k}) ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 1)) ∧ ¬ p ∣ Nat.card (GLk 1)} =
      {p : ℕ | p.Prime ∧ Odd p ∧ Even (ord2 p) ∧ 1 < ord2 p ∧ ord2 p ≤ 2} ∪ {2} ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 1)) ∧ ¬ p ∣ Nat.card (GLk 1)} = {2, 3} ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 2)) ∧ ¬ p ∣ Nat.card (GLk 2)} = {5} ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 3)) ∧ ¬ p ∣ Nat.card (GLk 3)} = {5} ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 4)) ∧ ¬ p ∣ Nat.card (GLk 4)} = {17} ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 5)) ∧ ¬ p ∣ Nat.card (GLk 5)} = {11, 17} ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 6)) ∧ ¬ p ∣ Nat.card (GLk 6)} = {11, 13, 17} ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 7)) ∧ ¬ p ∣ Nat.card (GLk 7)} = {11, 13, 17, 43} ∧
    {p : ℕ | p.Prime ∧ p ∣ Nat.card (Sp (Fin 8)) ∧ ¬ p ∣ Nat.card (GLk 8)} = {11, 13, 43, 257} ∧
    (∀ k : ℕ, 2 ≤ k → ∃ p : ℕ, 5 ≤ p ∧ p.Prime ∧ p ∣ Nat.card (Sp (Fin k)) ∧
      ¬ p ∣ Nat.card (GLk k)) := by sorry

end AutLimits
