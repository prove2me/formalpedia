-- Prove2me | Theorems.hex_75.hex_3b.Thm_RamanujanLiftTower136_Tower_level_class_count
-- name    : RamanujanLiftTower136.Tower.level_class_count
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T03:15:52.120526+00:00
-- url     : https://prove2.me/theorems/753bb092-142e-5617-8361-06afa4fd7fbd
-- title:
--   $|\mathrm{Cl}(E_n)|=2^n$
-- statement:
--   Let $F=\mathbb Q(\sqrt{17})$, $D=\left(\frac{-1,-3}{F}\right)$, and for $n\ge0$ let $E_n\subset D$ be the level-$n$ order of the tower. Then the number of right ideal classes of $E_n$ is
--
--   $$|\mathrm{Cl}(E_n)|=2^n .$$
--
--   Here an ideal class is an orbit of locally principal right $E_n$-ideals under left multiplication by $D^\times$.
--
--   This is the class-number assertion of Proposition 3.3 of the source (eq. (3.11)); it shows that the vertices $\{0,\dots,2^n-1\}$ of the $n$-th graph of the tower are in bijection with the ideal classes.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf, p.13-14 (PDF p.14-15), Proposition 3.3, eq. (3.11) (class count |Cl(E_n)| = 2^n via the Eichler mass formula)

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem level_class_count (n : ℕ) : Nat.card (ClassSet (levelOrder n)) = 2^n := by sorry
end RamanujanLiftTower136.Tower
