-- Prove2me | Theorems.hex_58.hex_af.Thm_RamanujanLostNotebook_PartI_entry_14_3_5
-- name    : RamanujanLostNotebook.PartI.entry_14_3_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:47:12.971991+00:00
-- url     : https://prove2.me/theorems/58af0351-6169-4685-871b-e5db7cbc09d9
-- title:
--   Two-point integral for the character eta product
-- statement:
--   Differs from the printed source: Entry 14.3.5 (p.318) uses an indefinite integral. We state its equivalent two-point identity A(q)=A(q₀)exp((1/9)∫_{q₀}^q f(−t)⁹/f(−t³)³ dt/t), for all q,q₀∈(0,1). This normalization is ours; Entry 14.3.6 separately fixes the constant at the upper endpoint. The independent pre-compile audit confirms this normalization: residual 1.08e−54 at (q,q₀)=(0.2,0.3), 2.24e−55 at (0.55,0.65), and zero when q=q₀=0.3 (55-digit working precision; numerical evidence, not a proof).
--   For all q,q₀∈(0,1), set A(x)=x^(1/9)∏_{n≥1}(1−x^n)^(nχ₃(n)). These products converge; every base 1−q^n and 1−q₀^n is positive for n≥1; f(−t³)³t is nonzero for every t between q₀ and q; the oriented integral is integrable; and A(q)=A(q₀) exp((1/9)∫_{q₀}^q f(−t)⁹/f(−t³)³ dt/t).
--
--   **Discrepancy from the printed source.** Differs from the printed source: Entry 14.3.5 (p.318) uses an indefinite integral. We state its equivalent two-point identity A(q)=A(q₀)exp((1/9)∫_{q₀}^q f(−t)⁹/f(−t³)³ dt/t), for all q,q₀∈(0,1). This normalization is ours; Entry 14.3.6 separately fixes the constant at the upper endpoint. The independent pre-compile audit confirms this normalization: residual 1.08e−54 at (q,q₀)=(0.2,0.3), 2.24e−55 at (0.55,0.65), and zero when q=q₀=0.3 (55-digit working precision; numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.5, p. 318.

import Mathlib
import Definitions.hex_b6.hex_af.Def_RamanujanLostNotebook_PartI_ch14_ch14A
import Definitions.hex_03.hex_c2.Def_RamanujanLostNotebook_PartI_ch14_ch14Chi3
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_14_3_5 (q q₀ : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (h00 : 0 < q₀) (h01 : q₀ < 1) :
    Multipliable (fun n : ℕ =>
      (1 - q ^ (n + 1)) ^ (((n + 1 : ℕ) : ℤ) * ch14Chi3 (n + 1))) ∧
    Multipliable (fun n : ℕ =>
      (1 - q₀ ^ (n + 1)) ^ (((n + 1 : ℕ) : ℤ) * ch14Chi3 (n + 1))) ∧
    (∀ n : ℕ, 0 < 1 - q ^ (n + 1)) ∧
    (∀ n : ℕ, 0 < 1 - q₀ ^ (n + 1)) ∧
    (∀ t : ℝ, t ∈ Set.uIcc q₀ q →
      (eulerF ((t : ℂ) ^ 3)).re ^ 3 * t ≠ 0) ∧
    IntervalIntegrable
      (fun t : ℝ =>
        (eulerF (t : ℂ)).re ^ 9 /
          ((eulerF ((t : ℂ) ^ 3)).re ^ 3 * t))
      MeasureTheory.volume q₀ q ∧
    ch14A q = ch14A q₀ *
      Real.exp ((1 / 9 : ℝ) *
        ∫ t in q₀..q,
          (eulerF (t : ℂ)).re ^ 9 /
            ((eulerF ((t : ℂ) ^ 3)).re ^ 3 * t)) := by sorry
end RamanujanLostNotebook.PartI
