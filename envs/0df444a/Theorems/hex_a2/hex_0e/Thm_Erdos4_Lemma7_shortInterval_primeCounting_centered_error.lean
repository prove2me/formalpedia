-- Prove2me | Theorems.hex_a2.hex_0e.Thm_Erdos4_Lemma7_shortInterval_primeCounting_centered_error
-- name    : Erdos4.Lemma7.shortInterval_primeCounting_centered_error
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:54:04.296692+00:00
-- url     : https://prove2.me/theorems/a20edd29-4b20-506b-9f2d-64dbaa7255b8
-- title:
--   Quantitative centered error for primes in short intervals
-- statement:
--   For every real $A>0$, there exists $C\ge0$ such that for all real $X,Y$ with $e\le X\le Y\le2X$,
--
--   $$
--   \left|\bigl(\pi(\lfloor Y\rfloor)-\pi(\lfloor X\rfloor)\bigr)-\frac{Y-X}{\log X}\right|
--   \le C\frac{X}{(\log X)^A}+\frac{(Y-X)\log 2}{(\log X)^2}.
--   $$
--
--   Here $\pi(N)=\mathrm{Nat.primeCounting}(N)$ is the count of primes $p\le N$. This gives arbitrary logarithmic savings together with a centered logarithmic-integral error, suitable for moving short intervals.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, Lemma 7 proof, paragraph after equation (6.28); Davenport, Multiplicative Number Theory, ch. 18

import Mathlib
import Definitions.hex_af.hex_a4.Def_ArtinSieve

open ArtinPrimitiveRoots Real

theorem Erdos4.Lemma7.shortInterval_primeCounting_centered_error
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, Real.exp 1 ≤ X → X ≤ Y → Y ≤ 2 * X →
      |((Nat.primeCounting ⌊Y⌋₊ : ℝ) - Nat.primeCounting ⌊X⌋₊) -
        (Y - X) / Real.log X| ≤
          C * (X * Real.log X ^ (-A)) +
            (Y - X) * Real.log 2 / (Real.log X) ^ 2 := by
  sorry
