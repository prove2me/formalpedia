-- Prove2me | Theorems.hex_5a.hex_e5.Thm_RamanujanLiftTower136_Tower_norm_generators_count
-- name    : RamanujanLiftTower136.Tower.norm_generators_count
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T03:27:35.040878+00:00
-- url     : https://prove2.me/theorems/5ae5188e-518c-576d-a4e6-a502c79ff3da
-- title:
--   $|S_p|=p+1$: sign classes of norm-$\pi$ elements of $E_0$
-- statement:
--   Let $F=\mathbb Q(\sqrt{17})$, $\omega=\frac{1+\sqrt{17}}2$, and let $E_0=O_F\langle 1,\eta i,\eta u,v\rangle$ be the base order of the definite quaternion algebra $D=\left(\frac{-1,-3}{F}\right)$. Let $p\equiv 1\pmod{17}$ be prime, let $s_p$ be the smaller root of $s^2-s-4\equiv0\pmod p$, and let $\pi$ be any totally positive generator of the prime ideal $P=(p,\omega-s_p)$ of $O_F$. Put
--
--   $$S_p=\{x\in E_0:\ \operatorname{nrd}(x)=\pi\}/\{\pm1\}.$$
--
--   Then
--
--   $$|S_p|=p+1 .$$
--
--   This is the counting assertion of Lemma 4.1 of the source: the $p+1$ sign classes are the edge labels of the tower, one for each line of $\mathbb F_p^2$ (equivalently, each integral right $E_0$-ideal of reduced norm $P$).
--
--   **Formalization Note** $S_p$ is the quotient of $\{x\in E_0:\operatorname{nrd}(x)=\pi\}$ by the relation $x=y$ or $x=-y$, and $|\cdot|$ is `Nat.card`.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf, p.16 (PDF p.17), Lemma 4.1 (first assertion: |S_p| = p+1)

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem norm_generators_count (p : ℕ) (hp : admissible p) (pi : F)
    (hpositive : totallyPositive pi) (hprincipal : principalIdeal pi = idealAsModule (P p)) :
    Nat.card (SignClass pi) = p+1 := by sorry
end RamanujanLiftTower136.Tower
