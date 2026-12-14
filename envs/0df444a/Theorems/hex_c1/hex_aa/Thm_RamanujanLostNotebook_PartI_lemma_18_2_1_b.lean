-- Prove2me | Theorems.hex_c1.hex_aa.Thm_RamanujanLostNotebook_PartI_lemma_18_2_1_b
-- name    : RamanujanLostNotebook.PartI.lemma_18_2_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:49.145353+00:00
-- url     : https://prove2.me/theorems/c1aa79f3-6980-49cc-a6a3-5da62ff35d38
-- title:
--   Alternating hyperbolic moment of order 2
-- statement:
--   For every real 0<x<1, set z=₂F₁(1/2,1/2;1;x)=∑_{n≥0}binom(2n,n)² x^n/16^n and y=πz(1-x)/z(x). Both defining series converge, z,y are positive, and ∑_{n≥0}(-1)^n(2n+1)^2/sinh((2n+1)y/2) = z^3(1 - x)√x/2, with absolute convergence.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Lemma 18.2.1, p. 399.

import Mathlib
import Definitions.hex_50.hex_cf.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticY
import Definitions.hex_b8.hex_48.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticZ

namespace RamanujanLostNotebook.PartI
theorem lemma_18_2_1_b (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ch18EllipticZ x ∧ 0 < ch18EllipticY x ∧
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * x ^ n) ∧
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * (1 - x) ^ n) ∧
      HasSum (fun n : ℕ => (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) ^ 2 / Real.sinh (((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x / 2))
        (ch18EllipticZ x ^ 3 * (1 - x) * Real.sqrt x / 2) := by sorry
end RamanujanLostNotebook.PartI
