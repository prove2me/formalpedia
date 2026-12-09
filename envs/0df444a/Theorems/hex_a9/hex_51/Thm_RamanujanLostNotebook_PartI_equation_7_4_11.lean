-- Prove2me | Theorems.hex_a9.hex_51.Thm_RamanujanLostNotebook_PartI_equation_7_4_11
-- name    : RamanujanLostNotebook.PartI.equation_7_4_11
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:09:37.183466+00:00
-- url     : https://prove2.me/theorems/a951b85c-d2bf-4353-9718-bdf9e2dd9af4
-- title:
--   Rogers–Ramanujan all-order flat remainder
-- statement:
--   Source display: equation (7.4.11), derived in the proof of Entry 7.4.1; it is not a numbered Theorem. For every x>0, R(1,e^{-x}) is the ratio of the four printed q-products and its convergents converge positively. Its logarithm after division by (√5−1)/2 differs from x/5 by O(x^N) for every positive integer N. R(a,e^{−x}) is the limit of 1/(1+a e^{−x}/(1+a e^{−2x}/(1+…))). Set ρ(a)=2/(1+√(1+4a)) and H_R=log(R/ρ). With q=e^{−x}, R(1,q)=(q;q⁵)∞(q⁴;q⁵)∞/[(q²;q⁵)∞(q³;q⁵)∞].
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Theorem (7.4.11), p. 195, eq. (7.4.11).

import Mathlib
import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_00.hex_a9.Def_RamanujanLostNotebook_PartI_ch07_ch07PochConverges
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem equation_7_4_11 :
    (∀ x : ℝ, 0 < x → ch07PochConverges 5 x ∧ 0 < ch07RR 1 x ∧
      ch07CFConverges (ch07RRNumerator 1 x) (fun _ => 1) ((ch07RR 1 x : ℝ) : ℂ) ∧
      ch07RR 1 x = ch07Poch 5 1 x * ch07Poch 5 4 x /
        (ch07Poch 5 2 x * ch07Poch 5 3 x)) ∧
    ∀ N : ℕ, 1 ≤ N →
      (fun x : ℝ => Real.log (ch07RR 1 x / ((Real.sqrt 5 - 1) / 2)) - x / 5)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ N) := by sorry
end RamanujanLostNotebook.PartI
