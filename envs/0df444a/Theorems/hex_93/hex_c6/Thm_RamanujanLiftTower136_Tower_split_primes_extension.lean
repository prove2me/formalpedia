-- Prove2me | Theorems.hex_93.hex_c6.Thm_RamanujanLiftTower136_Tower_split_primes_extension
-- name    : RamanujanLiftTower136.Tower.split_primes_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:04:29.582509+00:00
-- url     : https://prove2.me/theorems/93c6aa80-c177-51d8-b254-02ae729714be
-- title:
--   §1 remark: $X^2-X-4$ splits mod every odd prime $p\ne17$ with $(p/17)=1$ (e.g. $p=13,19,43$)
-- statement:
--   This formalizes the arithmetic behind the remark after Corollary 1.2: the splitting step of the construction extends from $p\equiv1\pmod{17}$ to all odd primes $p$ with $\left(\frac p{17}\right)=1$.
--
--   **Statement.**
--
--   1. **Splitting at quadratic residues.** Let $p$ be a prime with $p\ne2,17$ such that $p$ is a square modulo $17$. Then $X^2-X-4$ has two distinct roots in $\mathbb F_p$. Equivalently, $p$ splits in $F=\mathbb Q(\sqrt{17})$ as $(p)=PP'$, which is the input needed for the prime ideal $P$ in (3.3).
--
--   2. **The case of the main theorem.** Every $p\equiv1\pmod{17}$ is a square modulo $17$, so part 1 contains the split-prime statement for the main theorem.
--
--   3. **Examples.** $13\equiv8^2$, $19\equiv6^2$, and $43\equiv3^2\pmod{17}$, and $13,19,43$ are prime. These are the source's examples $p=13,19,43$.
--
--   The proof uses quadratic reciprocity: since $17\equiv1\pmod4$, $17$ is a square modulo $p$ exactly when $p$ is a square modulo $17$. With $y^2=17$ in $\mathbb F_p$, the roots are $(1\pm y)/2$, distinct because $p\ne17$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 1, remark after Corollary 1.2: 'the construction in the proof extends to odd primes p such that (p/17) = 1, i.e. to primes p ≥ 3 such that p ≡ x^2 (mod 17) for some x ∈ Z. For example, it holds for p = 13, 19, 43, etc.'; Section 3.2: 'Quadratic reciprocity implies that 17 is a nonzero square modulo p, so X^2 − X − 4 has two distinct roots in F_p.'

import Mathlib

theorem RamanujanLiftTower136.Tower.split_primes_extension :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → IsSquare ((p : ℕ) : ZMod 17) →
      ∃ s t : ZMod p, s ≠ t ∧ s ^ 2 - s - 4 = 0 ∧ t ^ 2 - t - 4 = 0) ∧
    (∀ p : ℕ, p % 17 = 1 → IsSquare ((p : ℕ) : ZMod 17)) ∧
    (IsSquare ((13 : ℕ) : ZMod 17) ∧ IsSquare ((19 : ℕ) : ZMod 17) ∧
      IsSquare ((43 : ℕ) : ZMod 17) ∧ Nat.Prime 13 ∧ Nat.Prime 19 ∧ Nat.Prime 43) := by sorry
