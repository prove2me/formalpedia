-- Prove2me | Theorems.hex_7a.hex_62.Thm_FourBlockIP_Thm2_value_function_midpoint_convex
-- name    : FourBlockIP.Thm2.value_function_midpoint_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:55.280301+00:00
-- url     : https://prove2.me/theorems/7a62115a-9048-5730-9cbc-f7d4ca6373e2
-- title:
--   The value function (5) of a 4-block IP is integer midpoint convex (Koutecký–Lassota–Ligthart, proof of Theorem 2)
-- statement:
--   There is an absolute constant $c$ such that for all $r,s,\Delta\in\mathbb Z_{\ge0}$ there is an integer $M$ with
--
--   $$1\le M\le2^{(c(\bar r+s)\bar\Delta)^{\bar r(\bar r+s)}},\qquad\bar r=\max(r,1),\ \bar\Delta=\max(\Delta,1),$$
--
--   with the following property. Let $I$ be a 4-block instance with $r$ global rows, $s$ local rows per block, $n\ge1$ blocks and blocks $B_i,D_i$ with entries bounded by $\Delta$, and let
--
--   $$A=\begin{pmatrix}B_1&\cdots&B_n\\D_1&&\\&\ddots&\\&&D_n\end{pmatrix}$$
--
--   be the $n$-fold matrix of the proof of Theorem 2. Let $\bar f$ be a separable convex function on the variables of $[A\ I]$ (with values in $\mathbb R\cup\{+\infty\}$) such that $\min\{\bar f(\bar x):[A\ I]\bar x=b,\ \bar x\in\mathbb Z\}$ is finite for every integral $b$. Then for every offset $r_0$ the value function (5),
--
--   $$h(z)=\min\{\bar f(\bar x):[A\ I]\,\bar x=r_0+Mz,\ \bar x\in\mathbb Z^{tn+r+sn}\},$$
--
--   is integer midpoint convex: $h(z)\le\frac12\big(h(z-p)+h(z+p)\big)$ for all integral $z,p$.
--
--   This is exactly the convexity hypothesis under which the framework (Lemma 7) applies to the 4-block instance in the proof of Theorem 2.
--
--   **Formalization Note** $A$ is `fwA I` from the published definition `FourBlockIP_Thm2_FrameworkInstance`, and $[A\ I]$ is `augment (fwA I)`; the statement matches hypothesis `h1` of the platform's Lemma 7. The assumption $n\ge1$ is needed for $[A\ I]$ to be an $n$-fold matrix (with $n=0$ the $r$ slack columns of the global rows form no brick). The entry bound $\bar\Delta=\max(\Delta,1)$ accounts for the identity columns.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 9, proof of Theorem 2: 'Note that [A, I] ∈ n-fold(r, s, Δ) (after permuting columns). ... Lemma 5 shows that [A, I] has the IDP after an M-dilation where M = 2^{O((r+s)Δ)^{r(r+s)}}. ... Lemma 4 shows that (5) is convex extensible on any line, which, in particular, implies that it is integer midpoint convex.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_b1.hex_98.Def_FourBlockIP_Thm2_FrameworkInstance

namespace FourBlockIP.Thm2

open FourBlockIP.FPT

theorem value_function_midpoint_convex : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ, 0 < M ∧
    M ≤ 2 ^ ((c * (max r 1 + s) * max delta 1) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ (I : Instance), I.r = r → I.s = s → I.delta = delta → 1 ≤ I.n →
      ∀ (r0 : Fin (I.r + I.n * I.s) → ℤ) (fbar : SepConvexExt (I.n * I.t + (I.r + I.n * I.s))),
        EverywhereFinite (augment (fwA I)) fbar →
        IntMidpointConvex (fun z => (valueFn (augment (fwA I)) fbar r0 M z).toReal) := by sorry

end FourBlockIP.Thm2
