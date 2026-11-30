-- Prove2me | Theorems.hex_c9.hex_f3.Thm_GirthBethe_Sharp_matchZ_law_bridge
-- name    : GirthBethe.Sharp.matchZ_law_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:14:17.12295+00:00
-- url     : https://prove2.me/theorems/c9f3557e-c565-5dc7-9124-89fb0acea1f2
-- title:
--   $\mathcal L(Z_v)=p_v$ and $\mathcal L(Z_v\mid X_u=w)=p_v^{X_u=w}$
-- statement:
--   Let $G=(L\sqcup R,E)$ be a finite bipartite graph and let $\mu$ be a weight vector on its perfect matchings $M$, recorded as bijections $X:L\to R$ along edges. For a vertex $v$ let $Z_v$ be the edge of $M$ at $v$, for $u\in L$ let $X_u$ be the partner of $u$, and let $p_e=\mathbb P(e\in M)$ and $p^{X_u=w}_e=\mathbb P(e\in M\mid X_u=w)$. Identifying the values of $Z_v$ with the edges at $v$,
--
--   $$\mathcal L(Z_v)=p_v=(p_e)_{e\ni v},\qquad \mathcal L(Z_v\mid X_u=w)=p^{X_u=w}_v .$$
--
--   **Formalization Note** When $\mathbb P(X_u=w)=0$ both conditional objects are defined as the unconditional ones, so the second identity holds without any positivity assumption.
-- source:
--   Dong–Jain, Optimal girth-dependent bounds for the Bethe approximation of the permanent, STOC 2027 submission #705, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/705.pdf, p. 10, the identities stated before Proposition 3.5

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset
namespace GirthBethe.Sharp

/-- §3, p. 10: identifying the values of `Z_v` with the edges at `v`, `L(Z_v) = p_v` and `L(Z_v | X_u = w) = p_v^{X_u = w}` (with the same null-event convention on both sides). -/
theorem matchZ_law_bridge {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (μ : PerfMatching E → ℝ) (v : L ⊕ R) (u : L) (w : R) :
    law μ (matchZ v) = localVec (edgeMarg μ) v ∧
      condLaw μ (matchZ v) (matchX u) w = localVec (condMarg μ u w) v := by sorry

end GirthBethe.Sharp
