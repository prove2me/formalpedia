-- Prove2me | Theorems.hex_a3.hex_52.Thm_RamanujanLiftTower136_Tower_ideal_norm_principal
-- name    : RamanujanLiftTower136.Tower.ideal_norm_principal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:28:34.357436+00:00
-- url     : https://prove2.me/theorems/a35212de-bd0e-57d1-bb7b-ab404152eb77
-- title:
--   Section 3.1: $N(a\mathcal O_F)=|N_{F/\mathbb Q}(a)|$, $N(Q)=2$, $N(P)=p$
-- statement:
--   This formalizes the norm conventions of Section 3.1 together with the norm values in (3.2) and (3.3).
--
--   **Setting.** $F=\mathbb Q(\sqrt{17})$, $\mathcal O_F=\mathbb Z[\omega]$ with $\omega=(1+\sqrt{17})/2$. For a nonzero ideal $I\subseteq\mathcal O_F$ the ideal norm is $N(I)=|\mathcal O_F/I|$, and $N_{F/\mathbb Q}(a)=\tau_+(a)\tau_-(a)$ is the field norm. In the coordinates $a+b\omega$,
--   $$N_{F/\mathbb Q}(a+b\omega)=a^2+ab-4b^2 .$$
--
--   **Statement.**
--
--   1. For every $z\in\mathcal O_F$,
--   $$N(z\mathcal O_F)=|N_{F/\mathbb Q}(z)| .$$
--
--   2. Consequently $N\big((a+b\omega)\mathcal O_F\big)=|a^2+ab-4b^2|$ for all $a,b\in\mathbb Z$.
--
--   3. $N(Q)=2$ for $Q=(2,\omega)$.
--
--   4. $N(P)=p$ for $P=P_p=(p,\omega-s_p)$ and every prime $p\equiv1\pmod{17}$.
--
--   These are the ideal norms that fix the local sizes: $Q$ controls binary precision and $P$ has $p+1$ ideal neighbors.
--
--   **Formalization Note** The ideal norm is Mathlib's `Ideal.absNorm`, which is the cardinality of the quotient (and $0$ for the zero ideal, matching $N_{F/\mathbb Q}(0)=0$). `QuadraticAlgebra.norm` is the field norm $x^2-17y^2$ of $x+y\sqrt{17}$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.1: 'We write its ideal norm with parentheses, N(I) := |O_F/I|. For a nonzero principal ideal this satisfies N(aO_F) = |N_{F/Q}(a)|.'; Section 3.2, (3.2) 'N(Q) = N(Q′) = 2' and (3.3) 'N(P) = p'.

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem ideal_norm_principal :
    (∀ z : OF, ((Ideal.absNorm (Ideal.span {z}) : ℕ) : ℚ) = |QuadraticAlgebra.norm (z : F)|) ∧
    (∀ (z : OF) (a b : ℤ), (z : F) = a + b * omega →
      Ideal.absNorm (Ideal.span {z}) = (a ^ 2 + a * b - 4 * b ^ 2).natAbs) ∧
    Ideal.absNorm Q = 2 ∧
    (∀ p : ℕ, admissible p → Ideal.absNorm (P p) = p) := by sorry
end RamanujanLiftTower136.Tower
