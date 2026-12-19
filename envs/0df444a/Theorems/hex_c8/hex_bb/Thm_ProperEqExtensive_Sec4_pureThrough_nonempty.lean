-- Prove2me | Theorems.hex_c8.hex_bb.Thm_ProperEqExtensive_Sec4_pureThrough_nonempty
-- name    : ProperEqExtensive.Sec4.pureThrough_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:42:18.653862+00:00
-- url     : https://prove2.me/theorems/c8bb2e21-66b2-52da-8071-c5727a99b445
-- title:
--   Every sequence is played by some pure strategy ($S_\sigma\neq\varnothing$)
-- statement:
--   Let $S\subset\{0,1\}^\Sigma$ be the set of pure sequence-form strategies of a tree-form decision problem, that is, the $0/1$ points of the sequence-form polytope $X$. For every sequence $\sigma\in\Sigma$ the set of pure strategies that play to $\sigma$,
--
--   $$S_\sigma=\{s\in S : s[\sigma]=1\},$$
--
--   is nonempty.
--
--   The paper uses the sets $S_\sigma$ throughout Section 4: $u^\ast(\sigma)$ in LP (3) is the best value of a strategy that plays to $\sigma$, and the proof of Theorem 4.2 selects maximum-probability pure strategies in $S_\sigma$ (Lemma 4.3). Nonemptiness makes these objects well defined. The witness is the pure strategy that follows the path to $\sigma$ at every decision point on it and picks an arbitrary action elsewhere.
--
--   **Formalization Note** $S$ is `TFDP.pure` and $S_\sigma$ is `TFDP.pureThrough σ`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, pp. 9–11 (PDF pp. 11–13): LP (3) for u*(σ) and the sets S_σ used in Lemma 4.3 and the proof of Theorem 4.2.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem pureThrough_nonempty (T : TFDP) (σ : Fin T.m) : (T.pureThrough σ).Nonempty := by sorry

end ProperEqExtensive.Sec4
