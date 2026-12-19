-- Prove2me | Theorems.hex_cb.hex_fc.Thm_ProperEqExtensive_Sec4_ustar_root_isGreatest
-- name    : ProperEqExtensive.Sec4.ustar_root_isGreatest
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:19:05.905898+00:00
-- url     : https://prove2.me/theorems/cbfcf0cb-031e-50b9-b007-cebe2263e330
-- title:
--   $u^\ast(\varnothing)$ is the best-response value $\max_{x\in X}\langle x,u\rangle$
-- statement:
--   Let $X$ be the sequence-form polytope of a tree-form decision problem, let $u\in\mathbb R^{\Sigma}$ be a utility vector, and let $u^\ast(\sigma)$ be the optimal value of LP (3):
--
--   $$u^\ast(\sigma)=\max\{\langle x,u\rangle : x\in X,\ x[\sigma]=1\}.$$
--
--   At the empty sequence $\varnothing$, LP (3) is the best-response problem itself: $u^\ast(\varnothing)$ is the greatest value of $\langle x,u\rangle$ over $X$, and it is attained,
--
--   $$u^\ast(\varnothing)=\max_{x\in X}\langle x,u\rangle .$$
--
--   This is why the sequential-properness condition compares every $u^\ast(\sigma)$ against $u^\ast(\varnothing)$. A strategy is a best response exactly when it achieves $u^\ast(\varnothing)$, and a sequence $\sigma$ with $u^\ast(\sigma)<u^\ast(\varnothing)$ cannot be played by any best response.
--
--   **Formalization Note** `TFDP.ustar u σ` is defined as the supremum of $\langle u,x\rangle$ over the face $\{x\in X: x[\sigma]=1\}$. `IsGreatest S a` means $a\in S$ and $a$ is an upper bound of $S$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 9 (PDF p. 11): LP (3) defining u*(sigma); at sigma = empty sequence the constraint x[empty]=1 holds on all of X.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ustar_root_isGreatest (T : TFDP) (u : Fin T.m → ℝ) :
    IsGreatest ((fun x => ip u x) '' T.seqPoly) (T.ustar u T.root) := by sorry

end ProperEqExtensive.Sec4
