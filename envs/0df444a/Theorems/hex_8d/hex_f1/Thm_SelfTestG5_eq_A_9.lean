-- Prove2me | Theorems.hex_8d.hex_f1.Thm_SelfTestG5_eq_A_9
-- name    : SelfTestG5.eq_A_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:20.660767+00:00
-- url     : https://prove2.me/theorems/8df116a1-f904-59d8-b012-412a6eec0689
-- title:
--   Equation (A.9) — the reduced predicate accepts a new answer pair iff some pair of old representatives is accepted by Lalonde's predicate
-- statement:
--   Let $w_6$ be Lalonde's predicate (bases (A.5), weight $D_6=\mathrm{diag}(2,2,2,2,1,1)$) and $F^A_x(a)$, $F^B_y(b)$ the old answer sets of Table 3. For all $x,y,a,b$:
--
--   $$w(x,y,a,b)=\max_{\alpha\in F^A_x(a),\ \beta\in F^B_y(b)}w_6(x,y,\alpha,\beta)\quad\text{(A.9)},$$
--
--   i.e. a pair of new answers is accepted exactly when at least one pair of its old representatives is accepted.
--
--   Differences from the source:
--   - reading: $w_6$ = Lalonde's original predicate of [6, Appendix A] → $w_6$ in the rotated coordinates (A.4)–(A.5) given by the paper; reason: the paper states that applying $O^{\mathsf T}$ preserves $u^{\mathsf T}S_6v$ and lists the bases in these coordinates; the rotation itself quotes [6]
--   - encoding: $\{0,1\}$-valued $w$ and a maximum → propositions and an existential; reason: the maximum of $\{0,1\}$ values over the nonempty sets of Table 3 is 1 iff some value is 1
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Equation (A.9) (reduction of the winning predicate), p. 13

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_dc.hex_b8.Def_SelfTestG5_Lalonde

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Equation (A.9)** (arXiv:2609.24349v1, p. 13). The reduced predicate accepts a pair of new
answers exactly when some pair of its old representatives (Table 3) is accepted by Lalonde's
predicate `w6` (in the coordinates of (A.4)–(A.5)):
`w(x, y, a, b) = max_{α ∈ F^A_x(a), β ∈ F^B_y(b)} w6(x, y, α, β)`. -/
theorem eq_A_9 (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    win x y a b ↔ ∃ α ∈ FA x a, ∃ β ∈ FB y b, win6 x y α β := by sorry

end SelfTestG5
