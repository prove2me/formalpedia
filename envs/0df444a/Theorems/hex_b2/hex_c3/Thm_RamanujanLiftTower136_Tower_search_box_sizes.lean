-- Prove2me | Theorems.hex_b2.hex_c3.Thm_RamanujanLiftTower136_Tower_search_box_sizes
-- name    : RamanujanLiftTower136.Tower.search_box_sizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:43:55.72298+00:00
-- url     : https://prove2.me/theorems/b2c3a6e7-c6d9-5e11-aaa2-255d079d32c0
-- title:
--   Search box sizes: $(2\lceil21p^{1/4}\rceil+1)^8\le45^8p^2$ and $(40\lceil\sqrt p\rceil+1)^2$
-- statement:
--   This formalizes the point counts of the two finite searches in Section 7.
--
--   1. **Coordinate box of Proposition 7.2.** Let $B_p=\lceil 21p^{1/4}\rceil$ be the coefficient bound (`coefficientBound p`). The box (7.5) $\{m\in\mathbb Z^8:|m_s|\le B_p\}$ (`coordinateBox p`) has exactly $(2B_p+1)^8$ points.
--
--   2. **The box has $O(p^2)$ points.** For every $p\ge1$,
--   $$|\text{box}|\le 45^8\,p^2 .$$
--   This is the source's statement "The box contains $O(p^{8/4})=O(p^2)$ integer points, with an absolute constant", with the explicit constant $45^8$.
--
--   3. **Box of Lemma 7.1.** The search box $|a|,|b|\le 20\lceil\sqrt p\rceil$ for the balanced generator has $(2\cdot20\lceil\sqrt p\rceil+1)^2$ points, which is $O(p)$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.1: proof of Proposition 7.2 ('The box contains O(p^{8/4}) = O(p^2) integer points, with an absolute constant') with the box (7.5), and proof of Lemma 7.1 ('Search |a|,|b| ≤ 20⌈√p⌉ ... The box has O(p) points')

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem search_box_sizes :
    (∀ p : ℕ, (coordinateBox p).card = (2 * coefficientBound p + 1) ^ 8) ∧
    (∀ p : ℕ, 1 ≤ p → ((coordinateBox p).card : ℝ) ≤ 45 ^ 8 * (p : ℝ) ^ 2) ∧
    (∀ p : ℕ,
      ((Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉)).product
        (Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉))).card =
        (2 * (20 * ⌈Real.sqrt p⌉) + 1).toNat ^ 2) := by sorry
end RamanujanLiftTower136.Tower
