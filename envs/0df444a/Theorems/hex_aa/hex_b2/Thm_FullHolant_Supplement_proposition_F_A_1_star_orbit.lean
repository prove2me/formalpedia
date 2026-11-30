-- Prove2me | Theorems.hex_aa.hex_b2.Thm_FullHolant_Supplement_proposition_F_A_1_star_orbit
-- name    : FullHolant.Supplement.proposition_F_A_1_star_orbit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:38:01.716138+00:00
-- url     : https://prove2.me/theorems/aab2fbe0-e6bc-51b3-b626-d67e6a96a713
-- title:
--   Proposition F.A.1(iii) — the bit-flip/variable-permutation orbit of $S_\star$ has $480$ elements (stabilizer of order $96$)
-- statement:
--   Let
--   $$S_\star = \{000000,\ 000011,\ 001100,\ 110011,\ 111100,\ 111111\} \subseteq \mathbb F_2^6 .$$
--   The hyperoctahedral group $\mathbb F_2^6 \rtimes S_6$, of order $64 \cdot 720 = 46080$, acts on $\mathbb F_2^6$ by permuting coordinates and then adding a fixed vector $a$ (flipping the bits in $a$). It therefore acts on subsets of $\mathbb F_2^6$. Then:
--
--   1. the orbit of $S_\star$ under this action has exactly $480$ elements;
--   2. exactly $96$ group elements $(\sigma, a)$ fix $S_\star$, consistent with $46080 = 480 \cdot 96$.
--
--   The $480$ supports of this orbit are the non-affine supports in the classification of Proposition F.A.1(iii). With the empty support and the $392$ affine supports they give the $873$ supports allowed for arity-six signatures in the order-three odd-dihedral case.
--
--   **Formalization Note.** Vectors of $\mathbb F_2^6$ are numbers below $64$. A permutation $\sigma$, given as a list (all $720$ are produced by `List.permutations'`), sends bit $i$ to bit $\sigma(i)$, and the flip $a$ acts by xor. A subset $S$ is encoded injectively as the mask $\sum_{x \in S} 2^x$. The orbit is the set of masks of the $46080$ images of $S_\star$, and its cardinality is `List.toFinset.card` of that list.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Proposition F.A.1(iii) ('... and the 480-element bit-flip/variable-permutation orbit of S⋆ = {000000, 000011, 001100, 110011, 111100, 111111}'), p.F-72 (PDF p.90); S⋆ also in Equation (F.25), p.F-42.

import Mathlib

namespace FullHolant.Supplement

theorem proposition_F_A_1_star_orbit :
    let Sstar : List ℕ := [0, 3, 12, 51, 60, 63]
    let act : List ℕ → ℕ → ℕ → ℕ := fun σ a x =>
      ((List.range 6).map (fun i => if x.testBit i then 2 ^ (σ.getD i 0) else 0)).sum ^^^ a
    let img : List ℕ → ℕ → ℕ := fun σ a => (Sstar.map (fun x => 2 ^ act σ a x)).sum
    let L := (List.range 6).permutations'.flatMap (fun σ => (List.range 64).map (img σ))
    L.length = 46080 ∧ L.toFinset.card = 480 ∧
      ((List.range 6).permutations'.flatMap
        (fun σ => (List.range 64).filter (fun a => img σ a = img (List.range 6) 0))).length = 96 := by sorry

end FullHolant.Supplement
