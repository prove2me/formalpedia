-- Prove2me | Theorems.hex_d3.hex_fd.Thm_syracuse_record_profile_height_bound
-- name    : syracuse_record_profile_height_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-06T19:10:00.642198+00:00
-- url     : https://prove2.me/theorems/d3fd4ae9-45a1-5c48-86cd-5b20b9a49695
-- title:
--   Record-profile height bound for $3x+k$ run sequences
-- statement:
--   Let $k\ge0$ and let $X_0,X_1,\dots$ be natural numbers with $X_j+k>0$ such that each $X_{j+1}$ arises from $X_j$ by one run of the map $x\mapsto(3x+k)/2^{v}$: for run data $m_j,b_j\ge0$ and the valuation word $u_j=(1^{m_j},\,b_j+1)$,
--   $$2^{\sum u_j}X_{j+1}=3^{|u_j|}X_j+k\,c(u_j),$$
--   where $c$ is the Syracuse affine constant. Fix $M$ with $M+k>0$ and write $Z_j=\log_2\frac{X_j+k}{M+k}$. Let $\lambda\ge0$ with $Z_0\le\lambda$, and suppose that among $Z_1,\dots,Z_n$ at most $R$ are *fresh records above $\lambda$* (an index $i$ with $Z_i>\lambda$ and $Z_i>Z_j$ for all $1\le j<i$). Then for every $1\le i\le n$, with $\delta=\log_2 3$,
--   $$Z_i\le\lambda+(\delta^{R}-1)\bigl(\lambda+\log_2(M+k)\bigr).$$
--
--   Only the run that creates a fresh record can raise the height cap, and it can multiply the shifted logarithmic height by at most $\delta$, because a run of $a$ odd steps starts at a state with $2^{a}\mid X+k$. Applied to the plateaux of a $3x+k$ cycle this proves the [additive area law](https://prove2.me/theorems/d812a4b3-3ee3-52bc-a141-ebb88f03db6e) for every cycle whose plateaux above an affordable level contain boundedly many fresh records, however wide they are.
-- source:
--   Original research, collatz-frontier project (Zinan Huang and Xiang Huang, 2026-12-06): additive area law program for generalized Syracuse cycles; T1 and T2 are elementary lemmas proved there, T3 is the open conjecture they serve.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_record_profile_height_bound
    (X m b : ℕ → ℕ) (M k : ℕ) (lambda : ℝ) (n R : ℕ)
    (hpos : ∀ j, 0 < X j + k)
    (hMpos : 0 < M + k)
    (hreal : ∀ j,
      2 ^ (List.replicate (m j) 1 ++ [b j + 1]).sum * X (j + 1) =
        3 ^ (List.replicate (m j) 1 ++ [b j + 1]).length * X j +
          k * syracuseAffineConstant (List.replicate (m j) 1 ++ [b j + 1]))
    (hlambda : 0 ≤ lambda)
    (hboundary :
      Real.logb (2 : ℝ) ((((X 0 + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))) ≤ lambda)
    (hrecords :
      ((Finset.range n).filter (fun i =>
        lambda < Real.logb (2 : ℝ) ((((X (i + 1) + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))) ∧
          ∀ j ∈ Finset.range i,
            Real.logb (2 : ℝ) ((((X (j + 1) + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))) <
              Real.logb (2 : ℝ) ((((X (i + 1) + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))))).card
        ≤ R)
    {i : ℕ} (hi : i < n) :
    Real.logb (2 : ℝ) ((((X (i + 1) + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))) ≤
      lambda + ((Real.logb (2 : ℝ) (3 : ℝ)) ^ R - 1) *
        (lambda + Real.logb (2 : ℝ) (((M + k : ℕ) : ℝ))) := by
  sorry
