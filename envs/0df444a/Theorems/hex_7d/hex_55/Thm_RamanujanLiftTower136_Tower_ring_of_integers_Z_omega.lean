-- Prove2me | Theorems.hex_7d.hex_55.Thm_RamanujanLiftTower136_Tower_ring_of_integers_Z_omega
-- name    : RamanujanLiftTower136.Tower.ring_of_integers_Z_omega
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:57.984381+00:00
-- url     : https://prove2.me/theorems/7d55c1a3-54c9-5882-a053-7161fedb9f42
-- title:
--   §1.5: $\mathcal O_F=\mathbb Z[\omega]$ with $\omega^2=\omega+4$
-- statement:
--   This formalizes the description of the ring of integers of $F=\mathbb Q(\sqrt{17})$ in Section 1.5 of the paper:
--   $$\mathcal O_F=\mathbb Z[\omega]=\{a+b\omega: a,b\in\mathbb Z\},\qquad \omega=\frac{1+\sqrt{17}}2 .$$
--
--   **Statement.**
--
--   1. An element $z\in F$ satisfies a monic polynomial with integer coefficients if and only if $z=a+b\omega$ for some $a,b\in\mathbb Z$.
--
--   2. $\omega$ is a root of $X^2-X-4$, that is,
--   $$\omega^2=\omega+4 .$$
--
--   3. The coordinates are unique: $a+b\omega=a'+b'\omega$ with $a,b,a',b'\in\mathbb Z$ implies $a=a'$ and $b=b'$.
--
--   Thus $\{1,\omega\}$ is a $\mathbb Z$-basis of $\mathcal O_F$. Part 2 is the relation behind the polynomial $X^2-X-4$, whose roots modulo $p$ define the prime ideal $P=(p,\omega-s_p)$ used for adjacency.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 1.5: 'The arithmetic takes place in the quadratic field F = Q(√17) and its ring of integers O_F = Z[ω] = {a + bω : a, b ∈ Z}, ω = (1+√17)/2. The ring of integers consists of the elements of F satisfying a monic polynomial with integer coefficients.' and Section 3.2 (the polynomial X^2 − X − 4).

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower
theorem ring_of_integers_Z_omega :
    (∀ z : F, IsIntegral ℤ z ↔ ∃ a b : ℤ, z = (a : F) + (b : F) * omega) ∧
    omega ^ 2 = omega + 4 ∧
    (∀ a b a' b' : ℤ, (a : F) + (b : F) * omega = (a' : F) + (b' : F) * omega → a = a' ∧ b = b') := by sorry
end RamanujanLiftTower136.Tower
