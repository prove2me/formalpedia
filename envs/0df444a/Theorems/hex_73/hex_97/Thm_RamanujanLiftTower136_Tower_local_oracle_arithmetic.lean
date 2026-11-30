-- Prove2me | Theorems.hex_73.hex_97.Thm_RamanujanLiftTower136_Tower_local_oracle_arithmetic
-- name    : RamanujanLiftTower136.Tower.local_oracle_arithmetic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:57.863005+00:00
-- url     : https://prove2.me/theorems/7397a4b2-b1da-5f27-9aa2-e884f14e080f
-- title:
--   Prop 7.3 / (7.6) arithmetic: Hensel bit-lifting step, lift bit as $n$th digit, odd residues invertible mod $2^k$
-- statement:
--   This collects the elementary $2$-adic arithmetic used by the local adjacency oracle of Section 7.2 and its complexity analysis, Proposition 7.3.
--
--   1. **Hensel step.** Let $f(X)=X^2+bX+c$ with $b$ odd; this covers $X^2+3X-2$ and $X^2+X+2$, whose even roots $\alpha,z$ the oracle lifts. If $s\ge1$ and $f(x)\equiv0\pmod{2^s}$, then exactly one of $x$ and $x+2^s$ is a root modulo $2^{s+1}$:
--   $$2^{s+1}\mid f(x)\iff 2^{s+1}\nmid f(x+2^s).$$
--   This is the statement "a simple root modulo $2^s$ extends uniquely to one of $x$ and $x+2^s$ modulo $2^{s+1}$" in the proof of Proposition 7.3. Lifting the roots one bit at a time therefore uses $O(L)$ arithmetic steps.
--
--   2. **Reading the lift bit.** For every natural number $u$ and level $n$,
--   $$\frac{(u\bmod 2^{n+1})-(u\bmod 2^n)}{2^n}=\Big\lfloor\frac u{2^n}\Big\rfloor\bmod 2\in\{0,1\}.$$
--   So the bit $\beta_n(t,j)$ of (6.3) is the $n$th binary digit of the neighbor residue modulo $2^{n+1}$. In particular it equals $\lfloor u/2^n\rfloor$ when $0\le u<2^{n+1}$, as in step 4 of the oracle.
--
--   3. **Odd denominators are invertible.** For every $k$ and every odd integer $e$, the class of $e$ is a unit in $\mathbb Z/2^k\mathbb Z$. This justifies the modular inversion of the odd denominator $2c_jt+e_j$ in (7.6) and of the denominator $3$ in step 2.
--
--   **Formalization Note** Integer division and `%` are the natural-number floor division and least nonnegative residue.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.2: equation (7.6) ('The denominator is odd and hence invertible ... For a lift query return β_n(t,j) = ⌊u/2^n⌋') and proof of Proposition 7.3 ('A simple root modulo 2^s extends uniquely to one of x and x + 2^s modulo 2^{s+1}'); equation (6.3)

import Mathlib

theorem RamanujanLiftTower136.Tower.local_oracle_arithmetic :
    (∀ (b c x : ℤ) (s : ℕ), 1 ≤ s → Odd b → (2 : ℤ) ^ s ∣ x ^ 2 + b * x + c →
      ((2 : ℤ) ^ (s + 1) ∣ x ^ 2 + b * x + c ↔
        ¬ (2 : ℤ) ^ (s + 1) ∣ (x + 2 ^ s) ^ 2 + b * (x + 2 ^ s) + c)) ∧
    (∀ u n : ℕ, (u % 2 ^ (n + 1) - u % 2 ^ n) / 2 ^ n = u / 2 ^ n % 2 ∧ u / 2 ^ n % 2 < 2) ∧
    (∀ (k : ℕ) (e : ℤ), Odd e → IsUnit (e : ZMod (2 ^ k))) := by sorry
