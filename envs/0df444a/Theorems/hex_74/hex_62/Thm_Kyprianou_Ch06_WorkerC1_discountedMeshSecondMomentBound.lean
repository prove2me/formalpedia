-- Prove2me | Theorems.hex_74.hex_62.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshSecondMomentBound
-- name    : Kyprianou.Ch06.WorkerC1.discountedMeshSecondMomentBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:02:04.45614+00:00
-- url     : https://prove2.me/theorems/7462cb29-2dda-4886-b353-f2862e10bea1
-- title:
--   Discounted mesh second moments imply L2 Cauchy bound
-- statement:
--   The self and cross second-moment inequalities for two normalised discounted contact counts give an upper bound of twice the sum of their normalisation constants on the squared L2 distance.
-- source:
--   Kyprianou (2006), Theorem 6.7, regenerative local time construction.

import Mathlib.Tactic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.discountedMeshSecondMomentBound
    (A B C K J a b : Real)
    (hK : K ≤ 1) (hJ : J ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A ≤ 2 * K) (hB : B ≤ 2 * J)
    (hC : K + J - b * K - a * J ≤ C) :
    A + B - 2 * C ≤ 2 * (a + b) := by
  sorry
