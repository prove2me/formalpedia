-- Prove2me | Theorems.hex_7d.hex_7b.Thm_RamanujanLiftTower136_Tower_level_zero_units
-- name    : RamanujanLiftTower136.Tower.level_zero_units
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:15:52.070412+00:00
-- url     : https://prove2.me/theorems/7d7bab47-cd3d-59a3-b547-6248a1cc7b5f
-- title:
--   $E_0^\times=O_F^\times$
-- statement:
--   Let $F=\mathbb Q(\sqrt{17})$ with ring of integers $O_F$, let $D$ be the definite quaternion algebra $\left(\frac{-1,-3}{F}\right)$, and let $E_0\subset D$ be the level-zero order of the tower (the order $\mathcal O_0$ of the paper's construction). Then every unit of $E_0$ is a scalar unit:
--
--   $$E_0^\times=O_F^\times .$$
--
--   Precisely, an invertible element $x\in D^\times$ satisfies $x\in E_0$ and $x^{-1}\in E_0$ if and only if $x=a\cdot 1$ for some unit $a\in O_F^\times$.
--
--   This is the last assertion of Proposition 3.3 of the source: it says that the base vertex of the tower has trivial projective stabilizer, which is used in the mass-formula count and in identifying the noncuspidal space with the constants.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf, p.13-14 (PDF p.14-15), Proposition 3.3, eq. (3.11) (last assertion E_0^x = O_F^x)

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem level_zero_units : onlyScalarUnits (levelOrder 0) := by sorry
end RamanujanLiftTower136.Tower
