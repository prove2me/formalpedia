-- Prove2me | Theorems.hex_8c.hex_6c.Thm_FourBlockIP_Lemma7_line_extensible_midpoint_convex
-- name    : FourBlockIP.Lemma7.line_extensible_midpoint_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:36:52.088141+00:00
-- url     : https://prove2.me/theorems/8c6c3d09-7b02-5051-8401-1a0682dc501a
-- title:
--   Convex extensibility along every integer line implies integer midpoint convexity (proof of Lemma 7)
-- statement:
--   Let $h:\mathbb Z^m\to\mathbb R\cup\{\pm\infty\}$ be finite everywhere, i.e. $h(z)\in\mathbb R$ for all $z\in\mathbb Z^m$. Suppose that $h$ is convex extensible along every integer line: for all $x,d\in\mathbb Z^m$ there is a function $F:\mathbb R^m\to\mathbb R\cup\{+\infty\}$ with convex epigraph such that
--
--   $$F(x+kd)=h(x+kd)\qquad\text{for all }k\in\mathbb Z .$$
--
--   Then $h$ is integer midpoint convex:
--
--   $$h(x)\le\frac{h(x-d)+h(x+d)}{2}\qquad\text{for all }x,d\in\mathbb Z^m .$$
--
--   This is the observation that lets Lemma 7 weaken the hypothesis of Lemma 6 from convex extensibility of the value function (5) to integer midpoint convexity. In the 4-block application, Lemma 4 gives convex extensibility on every line, and this statement turns it into the midpoint convexity hypothesis of Lemma 7.
--
--   **Formalization Note** Values are taken in `EReal`, and the extension $F$ never takes the value $-\infty$ (`ConvexExtensibleOn` from `Definitions.Def_FourBlockIP_FPT_Convexity`). The line through $x$ in direction $d$ is $\{x+k\cdot d : k\in\mathbb Z\}$. Finiteness is assumed explicitly, matching the source's remark that (8) may be assumed finite.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), Section 3, p. 8, paragraph before Lemma 7: 'Since convex extensibility along Z^n ∩ L for any line L ⊆ R^n implies integer midpoint convexity and we can assume that (8) is finite, we can now close this gap by using Lemma 1.' Definitions (convex extensibility, integer midpoint convexity) as on p. 3.

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

namespace FourBlockIP.Lemma7

open FourBlockIP.FPT

theorem line_extensible_midpoint_convex {m : ℕ} (h : (Fin m → ℤ) → EReal)
    (hfin : ∀ z, h z ≠ ⊤ ∧ h z ≠ ⊥)
    (hline : ∀ x d : Fin m → ℤ, ConvexExtensibleOn h {z | ∃ k : ℤ, z = x + k • d}) :
    IntMidpointConvex (fun z => (h z).toReal) := by sorry

end FourBlockIP.Lemma7
