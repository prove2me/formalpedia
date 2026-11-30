-- Prove2me | Theorems.hex_69.hex_b1.Thm_RamanujanLiftTower136_Tower_random_walk_spectral_gap
-- name    : RamanujanLiftTower136.Tower.random_walk_spectral_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:53.758448+00:00
-- url     : https://prove2.me/theorems/69b195ea-e036-55c3-96d9-c1d103befffb
-- title:
--   (5.1): random-walk absolute spectral gap $\ge 1-2\sqrt{d-1}/d$
-- statement:
--   This formalizes the deduction after Proposition 5.1 that ends with the spectral-gap bound (5.1).
--
--   **Setting.** Let $d=p+1$ with $p\ge2$ (in the paper $p\equiv1\pmod{17}$ is prime). Let $A$ be the adjacency operator $(Ah)(t)=\sum_{j=1}^dh(f_j(t))$ of a $d$-regular graph, and let $W=A/d$ be the random-walk operator.
--
--   **Statement.**
--
--   1. $$2\sqrt p<p+1 .$$
--   So the trivial eigenvalue $d=p+1$ lies strictly outside the Ramanujan interval.
--
--   2. Let $h$ be an eigenfunction, $Ah=\lambda h$, with $|\lambda|\le2\sqrt p$. Then:
--
--      a. $h$ is an eigenfunction of $W$ with eigenvalue $\lambda/d$;
--
--      b. $$\Big|\frac\lambda d\Big|\le\frac{2\sqrt{d-1}}d ;$$
--
--      c. the gap is positive and bounded below:
--      $$1-\Big|\frac\lambda d\Big|\ \ge\ 1-\frac{2\sqrt{d-1}}d\ >\ 0 .$$
--
--   Applied to all nonconstant eigenvalues, this is the absolute spectral gap bound (5.1) of the random walk.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 5, after the proof of Proposition 5.1: 'Since p + 1 > 2√p, the eigenvalue d = p + 1 has multiplicity one ... Dividing adjacency by d gives the random-walk operator; its largest absolute nonconstant eigenvalue is at most 2√(d−1)/d. Its absolute spectral gap, one minus that quantity, is therefore at least 1 − 2√(d−1)/d. (5.1)'

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

namespace RamanujanLiftTower136.Tower
theorem random_walk_spectral_gap :
    (∀ p : ℕ, 2 ≤ p → 2 * Real.sqrt p < (p : ℝ) + 1) ∧
    (∀ {V : Type} [Fintype V] {d : ℕ} (f : Fin d → V → V) (p : ℕ), 2 ≤ p → d = p + 1 →
      ∀ (h : V → ℝ) (l : ℝ), (∀ t, ∑ j, h (f j t) = l * h t) → |l| ≤ 2 * Real.sqrt p →
      (∀ t, (∑ j, h (f j t)) / d = (l / d) * h t) ∧
      |l / d| ≤ 2 * Real.sqrt ((d : ℝ) - 1) / d ∧
      0 < 1 - 2 * Real.sqrt ((d : ℝ) - 1) / d ∧
      1 - 2 * Real.sqrt ((d : ℝ) - 1) / d ≤ 1 - |l / d|) := by sorry
end RamanujanLiftTower136.Tower
