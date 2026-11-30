-- Prove2me | Theorems.hex_ab.hex_88.Thm_DerivativeChainContinuation_positive_spoke_activation_row
-- name    : DerivativeChainContinuation.positive_spoke_activation_row
-- status  : Proved
-- author  : @labuka
-- created : 2026-10-26T23:20:26.133107+00:00
-- url     : https://prove2.me/theorems/ab882567-dd73-4a75-883d-39258aa432a3
-- title:
--   The actual degree-k row is a linear quotient in X^k
-- statement:
--   A positive quotient Q∈ℝ[X] means Q≠0, Q splits over ℝ, and every element of its root multiset is strictly positive. Multiplicities are retained; nonzero constants satisfy this condition. For natural k,r write S_(k,r,Q)(X)=X^r Q(X^k)∈ℂ[X], mapping the real coefficients into ℂ. The central multiplicity r is arbitrary. Assume k≥2, Q has positive degree, and S_(k,r,Q) has degree N=n+1. There exists a positive quotient V with degree exactly one such that the ordinary derivative of order N-k is V(X^k). In particular its central exponent is zero.
-- source:
--   Private analytic checkpoint d69f598e254dee1915468fa93b3e33b8e1b5b7d6: research-results/unified-20261025/greedy/RAY_THEOREM.md, SHA-256 0d8a115e7059d0fae02ca0217cd20d64fc1baaf2a83795a4b171fa556be44a57. Local formal commit 7200800a2f88105b736aa292a1ec518302074d94 (not asserted pushed), submission_sync/new_formal/greedy/positive/PositiveActivation.lean, lines 62-83, SHA-256 f08e9155f45a8e955a6385fca442b49a8cce7ab81cc0d6b3cc4d14e117a1c946.

import Mathlib
import Definitions.hex_d6.hex_f7.Def_DerivativeChainContinuation_PositiveSpokeClosure
import Definitions.hex_98.hex_12.Def_DerivativeChainPrivate_SpokeRows
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Polynomial DerivativeChainPrivate
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped BigOperators

theorem DerivativeChainContinuation.positive_spoke_activation_row (n k r : ℕ) (Q : Polynomial ℝ)
    (hk : 2≤k) (hQ : PositiveQuotient Q) (hQdegree : 0<Q.natDegree)
    (hdegree : (spokePoly k r Q).natDegree=n+1) :
    ∃ V : Polynomial ℝ, PositiveQuotient V ∧ V.natDegree=1 ∧
      derivative^[n+1-k] (spokePoly k r Q)=spokePoly k 0 V := by sorry
