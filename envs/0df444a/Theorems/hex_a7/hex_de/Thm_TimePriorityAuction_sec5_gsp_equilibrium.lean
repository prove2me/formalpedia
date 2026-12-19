-- Prove2me | Theorems.hex_a7.hex_de.Thm_TimePriorityAuction_sec5_gsp_equilibrium
-- name    : TimePriorityAuction.sec5_gsp_equilibrium
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:50.739673+00:00
-- url     : https://prove2.me/theorems/a7de9f5f-fd97-5f64-9c1f-b9fb3cca494c
-- title:
--   Section 5 — all bidding b* = u*_w − u*_l is a Nash equilibrium of the GSP auction and gives a type-symmetric SPNE
-- statement:
--   Section 5 (arXiv:2512.10094v3, p. 17). Let $n_w,n_l\ge1$ with $N=n_w+n_l\ge3$, linear costs and $V,C,\lambda,T>0$, and let $(k_l^*,k_w^*)$ be an interior type-symmetric equilibrium of the continuation game with payoffs $u_w^*,u_l^*$. The symmetric bid profile $b^*=u_w^*-u_l^*$ is a Nash equilibrium of the generalized second-price auction, and the combined profile $(b^*,k_l^*,k_w^*)$ is a type-symmetric subgame-perfect Nash equilibrium.
--
--   Differences from the source:
--   - encoding: generalized second-price auction, ties uniformly broken → gspPayoff with n_w slots: average over bid-consistent rankings drawn uniformly; bids in [0, ∞); reason: uniform random ranking among tied bidders is uniform tie-breaking
--   - encoding: type-symmetric subgame-perfect Nash equilibrium of the two-stage game → IsTSSPNE: type-symmetric continuation equilibrium plus all bidding b a NE of the GSP auction with values u_w − price, u_l; reason: reduced form, as for Proposition 3.3 (pp. 36-37)
-- source:
--   arXiv:2512.10094v3, Section 5 (generalized second-price bid equilibrium), p. 17

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Section 5, generalized second-price bid equilibrium** (arXiv:2512.10094v3, p. 17). For an
interior type-symmetric equilibrium `(k*_l, k*_w)` of the multi-winner continuation game with
payoffs `u*_w, u*_l`, the symmetric bid profile `b* = u*_w − u*_l` is a Nash equilibrium of the
generalized second-price auction, and `(b*, k*_l, k*_w)` is a type-symmetric subgame-perfect
Nash equilibrium. Atoms: (gsp-ne) and (spne). -/
theorem sec5_gsp_equilibrium (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (hN : 3 ≤ nw + nl)
    (V C lam T : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam) (hT : 0 < T) (kl kw : ℝ)
    (hkl : 0 < kl) (hkw : 0 < kw) (hNE : IsTSNE nw nl V C lam T kl kw) :
    IsPureNE (Set.Ici (0 : ℝ))
        (gspPayoff (nw + nl) nw (mwWinnerValue nw nl V C lam T kl kw)
          (mwLoserValue nw nl V C lam T kl kw))
        (fun _ => mwWinnerValue nw nl V C lam T kl kw - mwLoserValue nw nl V C lam T kl kw) ∧
      IsTSSPNE nw nl V C lam T
        (mwWinnerValue nw nl V C lam T kl kw - mwLoserValue nw nl V C lam T kl kw) kl kw := by sorry

end TimePriorityAuction
