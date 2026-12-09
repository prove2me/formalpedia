-- Prove2me | Theorems.hex_d2.hex_aa.Thm_RamanujanLostNotebook_PartI_lemma_7_3_1_s7
-- name    : RamanujanLostNotebook.PartI.lemma_7_3_1_s7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:10:11.207543+00:00
-- url     : https://prove2.me/theorems/d2aa802b-8588-4a3d-846f-0f9380d22970
-- title:
--   Odd-character L-value at 7
-- statement:
--   For any real primitive nonprincipal odd character modulo k≥3, the ordered Dirichlet series at s=7, grouped into complete periods, has sum given by the displayed Gauss-sum and character-moment formula. L(7,χ)=4π⁷i G_χ((31/3)k⁶M₁−(49/3)k⁴M₃+7k²M₅−M₇)/(315k⁸), where G_χ=∑_{r=1}^{k−1}χ(r)e^{2πir/k} and M_j=∑_{r=1}^{k−1}χ(r)r^j. L(s,χ) is the ordered sum ∑_{n≥1}χ(n)/n^s; complete-period grouping is used at s=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Lemma 7.3.1, p. 187, unnumbered display; (7.3.4)–(7.3.6).

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_32.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Gauss
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem lemma_7_3_1_s7 (k : ℕ) (χ : ℕ → ℝ) (hk : 3 ≤ k)
    (hχ : ch07Primitive k χ) (hodd : χ (k - 1) = -1) :
    HasSum (fun m : ℕ => (ch07LTerm k χ 7 m : ℂ))
      (4 * (Real.pi : ℂ) ^ 7 * Complex.I / (315 * (k : ℂ) ^ 8) * ch07Gauss k χ *
      ((31 / 3 : ℂ) * (k : ℂ) ^ 6 * (ch07Moment k χ 1 : ℂ) - (49 / 3 : ℂ) * (k : ℂ) ^ 4 * (ch07Moment k χ 3 : ℂ) +
        7 * (k : ℂ) ^ 2 * (ch07Moment k χ 5 : ℂ) - (ch07Moment k χ 7 : ℂ))) := by sorry
end RamanujanLostNotebook.PartI
