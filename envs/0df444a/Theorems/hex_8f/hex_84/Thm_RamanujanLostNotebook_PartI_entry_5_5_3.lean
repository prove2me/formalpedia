-- Prove2me | Theorems.hex_8f.hex_84.Thm_RamanujanLostNotebook_PartI_entry_5_5_3
-- name    : RamanujanLostNotebook.PartI.entry_5_5_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:04:08.927982+00:00
-- url     : https://prove2.me/theorems/8f84c076-8bb1-4977-b6f9-e9f714fed9d0
-- title:
--   Odd contraction of the unit-paired fraction
-- statement:
--   Differs from the printed source: We express the infinite display as its formal odd contraction: for every k the left (2k+1)st canonical numerator and denominator equal the right kth ones. This is the book’s proof, not an assertion of convergence for arbitrary sequences. Numerical equality is stated only when the common canonical denominator is nonzero, and the two corresponding sequences have equivalent finite limits. The limit equivalence explicitly requires eventually nonzero canonical denominators. This semantic clarification is ours.
--   For b₀+K(c_j/b_j), canonical continuants have P_-1=1,P_0=b₀,Q_-1=0,Q_0=1 and P_n=b_n P_(n-1)+c_n P_(n-2), Q_n=b_n Q_(n-1)+c_n Q_(n-2), n≥1. Indices start at 1. The left data are b₀=0, c=(1,−1,1,−1,1,…), b=(1,a₁,1,a₂,1,…); the right data are b₀=1,c_j=1,b_j=a_j. Let aⱼ be any complex sequence indexed from 1. In (5.5.6) the left (2k+1)st canonical pair equals the right kth canonical pair for every natural k. Whenever their denominator is nonzero, the values agree. On the domain of eventually nonzero canonical denominators, the odd left sequence and the right sequence converge to exactly the same finite limits. No convergence of the full left sequence is asserted.
--
--   **Discrepancy from the printed source.** We express the infinite display as its formal odd contraction: for every k the left (2k+1)st canonical numerator and denominator equal the right kth ones. This is the book’s proof, not an assertion of convergence for arbitrary sequences. Numerical equality is stated only when the common canonical denominator is nonzero, and the two corresponding sequences have equivalent finite limits. The limit equivalence explicitly requires eventually nonzero canonical denominators. This semantic clarification is ours.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.5.3, p. 142, eq. (5.5.6).

import Mathlib
import Definitions.hex_87.hex_04.Def_RamanujanLostNotebook_PartI_ch05_ch05AltDenom
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_e9.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05UnitPairNumer
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem entry_5_5_3 (a : ℕ → ℂ)  :
    (∀ k : ℕ,
      ch05P 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) = ch05P 1 ((fun _ => 1)) (a) k ∧
      ch05Q 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) = ch05Q 1 ((fun _ => 1)) (a) k ∧
      (ch05Q 1 ((fun _ => 1)) (a) k ≠ 0 →
        ch05P 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) / ch05Q 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) =
          ch05P 1 ((fun _ => 1)) (a) k / ch05Q 1 ((fun _ => 1)) (a) k)) ∧
    ((∀ᶠ k : ℕ in atTop, ch05Q 1 ((fun _ => 1)) (a) k ≠ 0) → ∀ z : ℂ,
      Tendsto (fun k : ℕ => ch05P 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) /
        ch05Q 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1)) atTop (𝓝 z) ↔
      Tendsto (fun k : ℕ => ch05P 1 ((fun _ => 1)) (a) k /
        ch05Q 1 ((fun _ => 1)) (a) k) atTop (𝓝 z)) := by sorry
end RamanujanLostNotebook.PartI
