-- Prove2me | Theorems.hex_c7.hex_ee.Thm_RamanujanLiftTower136_Tower_level_zero_class_number_one
-- name    : RamanujanLiftTower136.Tower.level_zero_class_number_one
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T07:03:58.265068+00:00
-- url     : https://prove2.me/theorems/c7ee74d3-149e-5b4b-8eab-0d883deb4566
-- title:
--   The base order $E_0$ has class number one
-- statement:
--   Let $F=\mathbb Q(\sqrt{17})$ with ring of integers $\mathcal O_F$, let $D=\left(\frac{-1,-3}{F}\right)$ be the fixed totally definite quaternion algebra, and let $E_0\subset D$ be the base order, that is, the Eichler order of level $Q^2$ at the prime $Q=(2,\omega)$ (the level order with $n=0$).
--
--   A right $E_0$-ideal is *locally principal* if each of its completions is a principal right ideal of the corresponding completion of $E_0$. Two such ideals $I,J$ are equivalent when $J=xI$ for a nonzero quaternion $x\in D^\times$, and $\mathrm{Cl}(E_0)$ denotes the set of equivalence classes. The statement is
--
--   $$|\mathrm{Cl}(E_0)|=1 .$$
--
--   Equivalently, every locally principal right $E_0$-ideal has the form $xE_0$ for some $x\in D^\times$.
--
--   This is the class-number-one input used throughout Sections 3 and 4 of the source. It makes each of the $p+1$ arithmetic ideal neighbours of norm $P$ principal, which is how the edge-label generators of Lemma 4.1 are produced. It is also the case $n=0$ of the class count $|\mathrm{Cl}(E_n)|=2^n$ of Proposition 3.3.
--
--   **Formalization Note** The class set is the platform's `ClassSet (levelOrder 0)`: locally principal right ideals of `levelOrder 0` modulo left multiplication by units of $D$.
-- source:
--   Ramanujan 2-lift towers via Hilbert modular forms (mission source), Section 1.5 Step 1 ("The base order E0 has class number one") and Proposition 3.3 with m = n+2, n = 0 (|Cl(E_n)| = 2^n), pp. 4 and 14

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem level_zero_class_number_one : Nat.card (ClassSet (levelOrder 0)) = 1 := by sorry
end RamanujanLiftTower136.Tower
