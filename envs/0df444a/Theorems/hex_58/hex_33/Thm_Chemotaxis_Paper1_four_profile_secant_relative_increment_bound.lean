-- Prove2me | Theorems.hex_58.hex_33.Thm_Chemotaxis_Paper1_four_profile_secant_relative_increment_bound
-- name    : Chemotaxis.Paper1.four_profile_secant_relative_increment_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:59:03.677992+00:00
-- url     : https://prove2.me/theorems/5833f02e-a5b5-5eaf-af40-ca6b95e7bebc
-- title:
--   Conditional relative increment bound for power secants with exponent between one and two
-- statement:
--   Let $1<m<2$ be a real exponent and let $M\ge 0$ and $B\ge 0$ be real bounds. Take real endpoints $a_1,a_2,b_1,b_2\in[0,M]$ with $b_1,b_2>0$. Let $h$ be a real increment scale, with no nonzero restriction and with division by zero interpreted as zero. Assume that for every interpolation parameter $\tau\in[0,1]$ the relative increment obeys $|(b_2-b_1)/h|\le B(\tau b_2+(1-\tau)b_1)$. For $s,r\in[0,M]$, let $D_m(s,r)$ be $(s^m-r^m)/(s-r)$ when $s\ne r$ and $ms^{m-1}$ when $s=r$.
--
--   Under the relative increment condition,
--   $$
--   |D_m(a_2,a_1)-D_m(b_2,b_1)|\left|\frac{b_2-b_1}{h}\right|\le mBM^{m-1}\bigl(|a_1-b_1|+|a_2-b_2|\bigr).
--   $$
--
--   The estimate controls the product of the secant discrepancy and the scaled increment of the positive reference pair. It is not an unweighted Lipschitz bound for the secants.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFourProfilePower.lean, lines 28-192, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a5.hex_3a.Def_Chemotaxis_Paper1_Theorem12MeanCoefficients
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.four_profile_secant_relative_increment_bound
    {m M B h a2 b2 a1 b1 : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : 0 < b2) (hb1pos : 0 < b1)
    (hrelative : ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 - b1) / h| ≤ B * (tau * b2 + (1 - tau) * b1)) :
    |meanCoefficient m a2 a1 -
        meanCoefficient m b2 b1| * |(b2 - b1) / h| ≤
      m * B * M ^ (m - 1) * (|a1 - b1| + |a2 - b2|) := by sorry
