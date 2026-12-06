-- Prove2me | Theorems.hex_cc.hex_f6.Thm_RamanujanLostNotebook_PartI_entry_5_5_4
-- name    : RamanujanLostNotebook.PartI.entry_5_5_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:05:40.825985+00:00
-- url     : https://prove2.me/theorems/ccf6646d-d9a1-4156-a0bc-0857fb694f7f
-- title:
--   Odd contraction of the cubic fraction
-- statement:
--   Differs from the printed source: We express the infinite display as its formal odd contraction: for every k the left (2k+1)st canonical numerator and denominator equal the right kth ones. This is the book’s proof, not an assertion of convergence for arbitrary sequences. Numerical equality is stated only when the common canonical denominator is nonzero, and the two corresponding sequences have equivalent finite limits. The limit equivalence explicitly requires eventually nonzero canonical denominators. This semantic clarification is ours. We require a primitive cube root: the printed phrase also permits ω=1, where at a₁=3 the first odd value is 2 but the right value is 5/4. The correction is ours; this is an exact rational counterexample.
--   For b₀+K(c_j/b_j), canonical continuants have P_-1=1,P_0=b₀,Q_-1=0,Q_0=1 and P_n=b_n P_(n-1)+c_n P_(n-2), Q_n=b_n Q_(n-1)+c_n Q_(n-2), n≥1. Indices start at 1. The left data are b₀=0,c=(1,−ω,−ω²,−ω,−ω²,…),b=(1,a₁,1,a₂,1,…); the right data are b₀=1,c=(ω,−1,−1,…),b_j=1+a_j. Let aⱼ be any complex sequence indexed from 1 and let ω be a primitive cube root of unity. In (5.5.7) the left (2k+1)st canonical pair equals the right kth canonical pair for every natural k. Whenever their denominator is nonzero, the values agree. On the domain of eventually nonzero canonical denominators, the odd left sequence and the right sequence converge to exactly the same finite limits. No convergence of the full left sequence is asserted.
--
--   **Discrepancy from the printed source.** We express the infinite display as its formal odd contraction: for every k the left (2k+1)st canonical numerator and denominator equal the right kth ones. This is the book’s proof, not an assertion of convergence for arbitrary sequences. Numerical equality is stated only when the common canonical denominator is nonzero, and the two corresponding sequences have equivalent finite limits. The limit equivalence explicitly requires eventually nonzero canonical denominators. This semantic clarification is ours. We require a primitive cube root: the printed phrase also permits ω=1, where at a₁=3 the first odd value is 2 but the right value is 5/4. The correction is ours; this is an exact rational counterexample.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.5.4, p. 142, eq. (5.5.7).

import Mathlib
import Definitions.hex_87.hex_04.Def_RamanujanLostNotebook_PartI_ch05_ch05AltDenom
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_dd.hex_82.Def_RamanujanLostNotebook_PartI_ch05_ch05CubeContract
import Definitions.hex_6d.hex_9f.Def_RamanujanLostNotebook_PartI_ch05_ch05CubeNumer
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem entry_5_5_4 (a : ℕ → ℂ) (omega : ℂ) (hw : IsPrimitiveRoot omega 3) :
    (∀ k : ℕ,
      ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) = ch05P 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k ∧
      ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) = ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k ∧
      (ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k ≠ 0 →
        ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) / ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) =
          ch05P 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k / ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k)) ∧
    ((∀ᶠ k : ℕ in atTop, ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k ≠ 0) → ∀ z : ℂ,
      Tendsto (fun k : ℕ => ch05P 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1) /
        ch05Q 0 (ch05CubeNumer omega) (ch05AltDenom a) (2 * k + 1)) atTop (𝓝 z) ↔
      Tendsto (fun k : ℕ => ch05P 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k /
        ch05Q 1 (ch05CubeContract omega) ((fun j => 1 + a j)) k) atTop (𝓝 z)) := by sorry
end RamanujanLostNotebook.PartI
