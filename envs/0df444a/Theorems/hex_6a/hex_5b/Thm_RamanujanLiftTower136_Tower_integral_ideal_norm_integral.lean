-- Prove2me | Theorems.hex_6a.hex_5b.Thm_RamanujanLiftTower136_Tower_integral_ideal_norm_integral
-- name    : RamanujanLiftTower136.Tower.integral_ideal_norm_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:37.943314+00:00
-- url     : https://prove2.me/theorems/6a5b4b09-0e61-5402-9daa-9ab1fffb6e1d
-- title:
--   §3.6: elements of orders have integral $\mathrm{trd},\mathrm{nrd}$; integral ideals have integral reduced norm
-- statement:
--   This formalizes the remark in Section 3.6 of the paper that the reduced norm of an ideal is integral when the ideal is integral.
--
--   **Setting.** An *order* $B\subseteq D=(-1,-3)_F$ is a full $\mathcal O_F$-lattice that contains $1$ and is closed under multiplication. A right ideal $I$ of $B$ is *integral* if $I\subseteq B$. The reduced norm of $I$ is
--   $$\mathrm{nrd}(I)=(\mathrm{nrd}(x):x\in I)\subseteq F .$$
--
--   **Statement.**
--
--   1. Every element $x$ of an order has integral reduced trace and reduced norm:
--   $$\mathrm{trd}(x)\in\mathcal O_F,\qquad\mathrm{nrd}(x)\in\mathcal O_F .$$
--
--   2. If $I\subseteq B$ for an order $B$, then $\mathrm{nrd}(I)\subseteq\mathcal O_F$, i.e. $\mathrm{nrd}(I)$ is an integral ideal.
--
--   Part 1 is the integrality of orders used throughout. For instance, it is what makes conjugation $\bar x=\mathrm{trd}(x)-x$ preserve $E_0$ in Lemma 4.1. Part 2 is the source's "integral when $I$ is integral".
--
--   **Formalization Note** $\mathcal O_F\subseteq F$ is written `idealAsModule ⊤`, the image of the unit ideal.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.6: 'Finally, the reduced norm of an ideal is the fractional ideal nrd(I) = (nrd(x) : x ∈ I) ⊂ F. It is a fractional ideal of O_F, integral when I is integral'; Lemma 4.1 proof: 'Conjugation preserves E_0, since x̄ = trd(x) − x and the reduced trace is integral.'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem integral_ideal_norm_integral :
    (∀ B : Set D, isOrder B → ∀ x ∈ B,
      (∃ t : OF, (t : F) = trd x) ∧ (∃ n : OF, (n : F) = nrd x)) ∧
    (∀ B I : Set D, isOrder B → I ⊆ B → idealNorm I ≤ idealAsModule ⊤) := by sorry
end RamanujanLiftTower136.Tower
