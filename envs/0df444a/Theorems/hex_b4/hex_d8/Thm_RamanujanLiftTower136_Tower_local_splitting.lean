-- Prove2me | Theorems.hex_b4.hex_d8.Thm_RamanujanLiftTower136_Tower_local_splitting
-- name    : RamanujanLiftTower136.Tower.local_splitting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:18.746832+00:00
-- url     : https://prove2.me/theorems/b4d834e7-2bd1-5cf6-b88a-f797f24854f6
-- title:
--   $D=(-1,-3)_F$ splits at every finite place of $\mathbb Q(\sqrt{17})$
-- statement:
--   Let $F=\mathbb Q(\sqrt{17})$ and let $D=\left(\frac{-1,-3}{F}\right)$ be the quaternion algebra with $i^2=-1$, $j^2=-3$, $ij=-ji$. For every finite place $R$ of $F$ (a nonzero prime of $O_F$), with completion $F_R$, the completed algebra $D_R=D\otimes_F F_R$ is split:
--
--   $$D_R\cong M_2(F_R)\quad\text{as }F_R\text{-algebras}.$$
--
--   This is the local splitting assertion of Proposition 3.1 of the source: $D$ is ramified exactly at the two real places of $F$, which is what makes $D$ a totally definite algebra with every finite completion a matrix algebra.
--
--   **Formalization Note** $D_R$ is the quaternion algebra $\left(\frac{-1,-3}{F_R}\right)$ over the adic completion of $F$ at $R$.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf, p.11 (PDF p.12), Proposition 3.1 (D_R is split at every finite prime R)

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem local_splitting :
    ∀ R : Place, Nonempty (LocalD R ≃ₐ[LocalField R] Matrix (Fin 2) (Fin 2) (LocalField R)) := by sorry
end RamanujanLiftTower136.Tower
