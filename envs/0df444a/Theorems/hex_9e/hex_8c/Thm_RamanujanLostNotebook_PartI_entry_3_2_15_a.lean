-- Prove2me | Theorems.hex_9e.hex_8c.Thm_RamanujanLostNotebook_PartI_entry_3_2_15_a
-- name    : RamanujanLostNotebook.PartI.entry_3_2_15_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:21:06.590002+00:00
-- url     : https://prove2.me/theorems/9e8cb50c-d7b8-4ee9-9129-293a3a5d6cba
-- title:
--   Product form of the Rogers radical a
-- statement:
--   (a;q)_∞=∏_{k≥0}(1-a q^k); eulerF(q)=(q;q)_∞, the book’s f(-q). For parameters (q : ℝ) (hq : 0 < q) (hq1 : q < 1). Let u=(11 + (eulerF (q : ℂ)).re ^ 6 / (q * (eulerF ((q : ℂ) ^ 5)).re ^ 6)) / 2, v=(1 + (eulerF ((Real.rpow q (1 / 5 : ℝ)) : ℂ)).re / (Real.rpow q (1 / 5 : ℝ) * (eulerF ((q : ℂ) ^ 5)).re)) / 2. Then Real.rpow (Real.sqrt (u ^ 2 + 1) - u) (1 / 5 : ℝ) = Real.rpow q (1 / 5 : ℝ) * (qPochInf (q : ℂ) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5) / (qPochInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 3) ((q : ℂ) ^ 5))).re. The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: The source leaves the real domain implicit; we state 0 < q < 1 and use positive real radicals. This interpretation follows the positive-variable arguments on pp. 90–91; no complex radical identity is claimed. On p. 94 the definition of 2v starts with 11. We use 1 as in Entry 3.2.7 (p. 89); the printed v radical disagrees numerically. The first u identity is unchanged by this correction. This correction is ours, with numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: The source leaves the real domain implicit; we state 0 < q < 1 and use positive real radicals. This interpretation follows the positive-variable arguments on pp. 90–91; no complex radical identity is claimed. On p. 94 the definition of 2v starts with 11. We use 1 as in Entry 3.2.7 (p. 89); the printed v radical disagrees numerically. The first u identity is unchanged by this correction. This correction is ours, with numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.15, p. 94.

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_15_a (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
  let u : ℝ := (11 + (eulerF (q : ℂ)).re ^ 6 / (q * (eulerF ((q : ℂ) ^ 5)).re ^ 6)) / 2
  let v : ℝ := (1 + (eulerF ((Real.rpow q (1 / 5 : ℝ)) : ℂ)).re / (Real.rpow q (1 / 5 : ℝ) * (eulerF ((q : ℂ) ^ 5)).re)) / 2
  ((q * (((eulerF ((q : ℂ) ^ 5))).re ^ 6)) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 5) * ((q : ℂ) ^ 5) ^ k)) ∧
  ((((Real.rpow q) ((1 / 5) : ℝ)) * ((eulerF ((q : ℂ) ^ 5))).re) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (((Real.rpow q) ((1 / 5) : ℝ)) : ℂ) * (((Real.rpow q) ((1 / 5) : ℝ)) : ℂ) ^ k)) ∧
  ((((qPochInf ((q : ℂ) ^ 2)) ((q : ℂ) ^ 5)) * ((qPochInf ((q : ℂ) ^ 3)) ((q : ℂ) ^ 5))) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (q : ℂ) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 4) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 2) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 3) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Real.rpow (Real.sqrt (u ^ 2 + 1) - u) (1 / 5 : ℝ) = Real.rpow q (1 / 5 : ℝ) * (qPochInf (q : ℂ) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5) / (qPochInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 3) ((q : ℂ) ^ 5))).re) := by sorry
end RamanujanLostNotebook.PartI
