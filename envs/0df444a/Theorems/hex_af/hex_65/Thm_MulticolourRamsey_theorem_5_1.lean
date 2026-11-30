-- Prove2me | Theorems.hex_af.hex_65.Thm_MulticolourRamsey_theorem_5_1
-- name    : MulticolourRamsey.theorem_5_1
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T20:56:03.83379+00:00
-- url     : https://prove2.me/theorems/af65c6d2-0216-5212-8b14-9784b0c6156c
-- title:
--   Theorem 5.1 — quantitative bound, $\delta = 2^{-160}r^{-12}$
-- statement:
--   Let $r \ge 2$ and set $\delta = 2^{-160} r^{-12}$. Then for every $k \ge 2^{200} r^{20}$,
--
--   $$R_r(k) \le e^{-\delta k}\, r^{rk}.$$
--
--   This is the explicit quantitative form of the main theorem, with a concrete constant $\delta$ polynomial in $r$ and an explicit threshold on $k$.
--
--   **Formalization Note.** $e^{-\delta k}$ is written `Real.exp (-(k / (2^160 * r^12)))`.
-- source:
--   Balister–Bollobás–Campos–Griffiths–Hurley–Morris–Sahasrabudhe–Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197 (2024), https://arxiv.org/abs/2410.17197, Theorem 5.1

import Mathlib
import Definitions.hex_5a.hex_cf.Def_AppliedComb_Ramsey_hypergraphRamseyNumber
open Filter Finset
open scoped BigOperators

namespace MulticolourRamsey
theorem theorem_5_1 (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    (AppliedComb.Ramsey.hypergraphRamseyNumber 2 r (fun _ => k) : ℝ) ≤
      Real.exp (-((k : ℝ) / ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12))) * (r : ℝ) ^ (r * k) := by sorry
end MulticolourRamsey
