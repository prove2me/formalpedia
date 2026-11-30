-- Prove2me | Theorems.hex_cc.hex_59.Thm_DemandResponse_SecondBest_c1hat_closed_form
-- name    : DemandResponse.SecondBest.c1hat_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:08:39.780829+00:00
-- url     : https://prove2.me/theorems/cc59d31a-4475-50d9-a9bc-7c321dbc9f18
-- title:
--   Closed forms $\hat c_1(z)=\tfrac12\bar\mu\,(z^-\wedge A_{\max})^2$ and $\hat a(z)\cdot\mathbf 1=\bar\mu\,(z^-\wedge A_{\max})$
-- statement:
--   Let $\hat a_i(z)=\mu_i\,(z^-\wedge A_{\max})$, $i=1,\dots,N$, be the consumer's optimal mean-effort response to the payment rate $z\in\mathbb R$ (Proposition 2.1), where $\mu_i>0$, $\bar\mu=\sum_i\mu_i$ and $c_1(a)=\tfrac12\sum_i a_i^2/\mu_i$. Then
--
--   $$\hat c_1(z):=c_1(\hat a(z))=\tfrac12\,\bar\mu\,(z^-\wedge A_{\max})^2,\qquad \hat a(z)\cdot\mathbf 1=\bar\mu\,(z^-\wedge A_{\max}).$$
--
--   These are the closed forms of the optimal effort cost and of the total consumption reduction behind the formula $H_m(z)$ of Proposition 2.1; they are used to evaluate the producer's objective under the optimal contract.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, p. 9, Proposition 2.1 (definitions of â and ĉ₁)

import Mathlib
import Definitions.hex_52.hex_ba.Def_DemandResponse_SecondBest_Hamiltonian

namespace DemandResponse.SecondBest

theorem c1hat_closed_form {N d : ℕ} (P : Params N d) (z : ℝ) :
    c1 P (ahat P z) = (1 / 2) * muBar P * min (negp z) P.Amax ^ 2 ∧
      (∑ i, ahat P z i) = muBar P * min (negp z) P.Amax := by sorry

end DemandResponse.SecondBest
