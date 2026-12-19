-- Prove2me | Theorems.hex_5e.hex_d7.Thm_TimePriorityAuction_sec5_ordering
-- name    : TimePriorityAuction.sec5_ordering
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:46.609552+00:00
-- url     : https://prove2.me/theorems/5ed77b42-2da5-529d-891a-9af4ac0c9d66
-- title:
--   Section 5 — every interior type-symmetric multi-winner equilibrium has 0 < k*_l < k*_w and 0 < u*_l < u*_w
-- statement:
--   Section 5 (arXiv:2512.10094v3, p. 17; Appendix B.3, B.4). Let $n_w,n_l\ge1$ with $N=n_w+n_l\ge3$, linear costs $Ck$ and $V,C,\lambda,T>0$. If $(k_l^*,k_w^*)$ is an interior type-symmetric equilibrium of the multi-winner continuation game, then $0<k_l^*<k_w^*$ and $0<u_l^*<u_w^*$.
--
--   Differences from the source:
--   - encoding: Tullock ratio k_i/(k_i + Σ k_{-i}) undefined when all efforts are 0 → Lean's x/0 = 0 in every payoff ratio; reason: the all-zero profile is never an equilibrium under this convention (a deviation to small k > 0 is profitable), so the equilibria are those of the paper
-- source:
--   arXiv:2512.10094v3, Section 5 (multi-winner effort and payoff ordering), p. 17

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Section 5, multi-winner effort and payoff ordering** (arXiv:2512.10094v3, p. 17;
Appendix B.3, B.4). With `nw, nl ≥ 1` (`N = nw + nl ≥ 3`), linear costs and `T > 0`, every
interior type-symmetric equilibrium `(k*_l, k*_w)` of the multi-winner continuation game satisfies
`0 < k*_l < k*_w` and `0 < u*_l < u*_w`. Atoms: (effort) and (payoff). -/
theorem sec5_ordering (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (hN : 3 ≤ nw + nl)
    (V C lam T : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam) (hT : 0 < T) (kl kw : ℝ)
    (hkl : 0 < kl) (hkw : 0 < kw) (hNE : IsTSNE nw nl V C lam T kl kw) :
    (0 < kl ∧ kl < kw) ∧
    (0 < mwLoserValue nw nl V C lam T kl kw ∧
      mwLoserValue nw nl V C lam T kl kw < mwWinnerValue nw nl V C lam T kl kw) := by sorry

end TimePriorityAuction
