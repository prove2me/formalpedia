-- Prove2me | Theorems.hex_a2.hex_61.Thm_RamanujanLiftTower136_Tower_admissible_degrees_data
-- name    : RamanujanLiftTower136.Tower.admissible_degrees_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:26.349701+00:00
-- url     : https://prove2.me/theorems/a261de98-67d0-44b7-9837-fc46bbeff3af
-- title:
--   Admissible degrees: infinitely many $p\equiv1\ (17)$, the first three are $103,137,239$
-- statement:
--   This records the arithmetic facts about the admissible primes stated after Theorem 1.1.
--
--   1. **Infinitely many degrees.** There are infinitely many primes $p\equiv1\pmod{17}$; this is Dirichlet's theorem. Hence Theorem 1.1 yields infinitely many degrees $d=p+1$, which is Corollary 1.2.
--
--   2. **The first three.** The primes $p\equiv1\pmod{17}$ below $240$ are exactly
--   $$103,\quad 137,\quad 239 .$$
--
--   3. **Quadratic residues.** The primes $13$, $19$, $43$ are quadratic residues modulo $17$:
--   $$\left(\frac{13}{17}\right)=\left(\frac{19}{17}\right)=\left(\frac{43}{17}\right)=1 .$$
--   These are the examples given for the extension of the construction to odd primes $p$ with $\left(\frac{p}{17}\right)=1$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 1, paragraph after Theorem 1.1 ('Dirichlet's theorem gives infinitely many primes p ≡ 1 (mod 17) ... The first three are 103, 137, 239'), Corollary 1.2, and the remark 'it holds for p = 13, 19, 43'

import Mathlib

theorem RamanujanLiftTower136.Tower.admissible_degrees_data :
    {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 17]}.Infinite ∧
    (∀ p : ℕ, p.Prime → p ≡ 1 [MOD 17] → p < 240 → p = 103 ∨ p = 137 ∨ p = 239) ∧
    ((103 : ℕ).Prime ∧ (137 : ℕ).Prime ∧ (239 : ℕ).Prime ∧
      103 ≡ 1 [MOD 17] ∧ 137 ≡ 1 [MOD 17] ∧ 239 ≡ 1 [MOD 17]) ∧
    (jacobiSym 13 17 = 1 ∧ jacobiSym 19 17 = 1 ∧ jacobiSym 43 17 = 1) := by sorry
