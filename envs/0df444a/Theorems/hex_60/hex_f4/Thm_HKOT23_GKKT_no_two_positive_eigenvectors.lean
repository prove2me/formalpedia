-- Prove2me | Theorems.hex_60.hex_f4.Thm_HKOT23_GKKT_no_two_positive_eigenvectors
-- name    : HKOT23.GKKT.no_two_positive_eigenvectors
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:15.764536+00:00
-- url     : https://prove2.me/theorems/60f4f8f4-472e-58f4-a255-a9d44537208f
-- title:
--   Nonpositive quadratic form off one vector excludes two positive eigenvectors
-- statement:
--   Let $E$ be a complex inner product space, let $T:E\to E$ be continuous and linear, and let $u\in E$. Suppose $\operatorname{Re}\langle z,Tz\rangle\le0$ whenever $\langle u,z\rangle=0$. There cannot exist orthogonal unit vectors $v,w\in E$ and positive real numbers $a,b$ such that
--   $$Tv=av,\qquad Tw=bw.$$
--
--   The formal conclusion is a contradiction under these hypotheses. This controls the positive spectral rank in the pure-state reconstruction analysis.
-- source:
--   Local Lean source: `Solutions/HKOT23PositiveRankOne.lean`, lines 8–46 (module `Solutions.HKOT23PositiveRankOne`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
set_option autoImplicit false
open scoped ComplexOrder
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.no_two_positive_eigenvectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (u v w : E)
    (hv : ‖v‖=1) (hw : ‖w‖=1) (hvw : inner ℂ v w=0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hTv : T v=(a:ℂ) • v) (hTw : T w=(b:ℂ) • w)
    (hq : ∀ z : E, inner ℂ u z=0 → (inner ℂ z (T z)).re ≤ 0) : False := by sorry
