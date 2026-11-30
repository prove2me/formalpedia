-- Prove2me | Theorems.hex_b3.hex_35.Thm_Kyprianou_Ch05_WorkerF_candidateLaplaceAlgebra
-- name    : Kyprianou.Ch05.WorkerF.candidateLaplaceAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:50.454987+00:00
-- url     : https://prove2.me/theorems/b335a9f6-bc1a-4255-993c-4dced8b3652c
-- title:
--   candidateLaplaceAlgebra
-- statement:
--   Substitute the two exponent identities and clear positive denominators.
-- source:
--   Kyprianou (2006), Exercise 5.8, analytic helper

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.candidateLaplaceAlgebra (eta d alpha beta c J K phi : ℝ)
    (he : 0 < eta) (ha : 0 < alpha) (hb : 0 ≤ beta)
    (hc : c = eta-d*alpha-J) (hp : phi = eta+d*beta+K) :
    alpha*(c+J+K)/(eta*(alpha+beta)) =
      alpha*phi/(eta*(alpha+beta)) - d*alpha/eta := by
  sorry
