-- Prove2me | Theorems.hex_d8.hex_12.Thm_syracuse_additive_area_law
-- name    : syracuse_additive_area_law
-- status  : Open
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:57:04.857501+00:00
-- url     : https://prove2.me/theorems/d812a4b3-3ee3-52bc-a141-ebb88f03db6e
-- title:
--   Additive area law for $3x+k$ cycles (conjecture)
-- statement:
--   Let $w$ be a primitive word of positive integers (no proper rotation equals $w$) with $p=|w|$, $H=\sum w$ and $D=2^H-3^p>0$, and let $c$ be the Syracuse affine constant. Let $k>0$ be odd and prime to $3$ with $D\mid k\,c(w^{(i)})$ for every rotation $w^{(i)}$; then $X_i=k\,c(w^{(i)})/D$ are the states of a cycle of $T_k(x)=(3x+k)/2^{v_2(3x+k)}$, and $w^{(i)}$ is the valuation word read from $X_i$. Assume the floor $X_i\ge2310000\,k$ for all $i$. Let $M=\min_i X_i$, call $i$ a *run entry* when the cyclically previous letter of $w$ is $\ge2$, and let $k_*=D/\gcd(D,c(w))$ be the least parameter of the cycle. The conjecture: there are constants $C_0$ and $d$ such that for all such $w,k$
--   $$\frac1h\sum_{i\ \text{run entry}}\log_2\frac{X_i+k}{M+k}\;\le\;C_0\bigl(\ln k_*+(1+\log_2 p)^d\bigr),$$
--   where $h$ is the number of run entries.
--
--   For $k=1$ it would give $h\gg p/(\log p)^{d}$ for every ordinary Collatz cycle above the floor, because each run of $a$ odd steps starts at a state with $v_2(X+1)=a$. The left side does not depend on the choice of $k$, only on $w$. Proved special cases include cycles whose low-to-low arcs have boundedly many runs (via the bounded-run growth bound (`syracuse_run_growth`)).
-- source:
--   Original research, collatz-frontier project (Zinan Huang and Xiang Huang, 2026-12-06): additive area law program for generalized Syracuse cycles; T1 and T2 are elementary lemmas proved there, T3 is the open conjecture they serve.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

/-- Additive area law for `3x + k` cycles (open).  For a primitive positive word `w` with
`D = 2 ^ w.sum - 3 ^ w.length > 0`, the periodic state at which the valuation word `w.rotate i`
is read is `X i = k * C (w.rotate i) / D` (here `C = syracuseAffineConstant`), and `w.rotate (i+1)`
is read at the state reached from `X i` by the first letter `w[i]`.  Run entries are the indices
whose cyclically previous letter `w[(i + |w| - 1) % |w|]` is `≥ 2`.  With `M = min X i` and
`ks = D / gcd D (C w)` the average over run entries of `log₂ ((X i + k) / (M + k))` is at most
`C₀ * (log ks + (1 + log₂ |w|) ^ d)` for constants `C₀`, `d` independent of `w` and `k`. -/
theorem syracuse_additive_area_law :
    ∃ (C₀ : ℝ) (d : ℕ), ∀ (w : List ℕ) (k D M ks : ℕ) (X : ℕ → ℕ),
      (∀ a ∈ w, 0 < a) →
      (∀ j : ℕ, 0 < j → j < w.length → w.rotate j ≠ w) →
      Odd k → Nat.Coprime k 3 →
      3 ^ w.length < 2 ^ w.sum →
      D = 2 ^ w.sum - 3 ^ w.length →
      (∀ i : ℕ, i < w.length → D ∣ k * syracuseAffineConstant (w.rotate i)) →
      (∀ i : ℕ, i < w.length → k * 2310000 * D ≤ k * syracuseAffineConstant (w.rotate i)) →
      (∀ i : ℕ, i < w.length → X i = k * syracuseAffineConstant (w.rotate i) / D) →
      (∃ i : ℕ, i < w.length ∧ X i = M) →
      (∀ i : ℕ, i < w.length → M ≤ X i) →
      ks = D / Nat.gcd D (syracuseAffineConstant w) →
      (∑ i ∈ (Finset.range w.length).filter
            (fun i => 2 ≤ w.getD ((i + w.length - 1) % w.length) 0),
          Real.logb 2 (((X i : ℝ) + k) / ((M : ℝ) + k))) /
        (((Finset.range w.length).filter
            (fun i => 2 ≤ w.getD ((i + w.length - 1) % w.length) 0)).card : ℝ)
        ≤ C₀ * (Real.log (ks : ℝ) + (1 + Real.logb 2 (w.length : ℝ)) ^ d) := by
  sorry
