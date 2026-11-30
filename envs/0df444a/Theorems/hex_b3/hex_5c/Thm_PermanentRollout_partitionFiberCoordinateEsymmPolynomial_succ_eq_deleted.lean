-- Prove2me | Theorems.hex_b3.hex_5c.Thm_PermanentRollout_partitionFiberCoordinateEsymmPolynomial_succ_eq_deleted
-- name    : PermanentRollout.partitionFiberCoordinateEsymmPolynomial_succ_eq_deleted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.173076+00:00
-- url     : https://prove2.me/theorems/b35c59a9-d8f9-488b-abba-113e3bea6e01
-- title:
--   PermanentRollout.partitionFiberCoordinateEsymmPolynomial_succ_eq_deleted
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.partitionFiberCoordinateEsymmPolynomial_succ_eq_deleted
    (t q : ℕ) (i : Fin t) :
    partitionFiberCoordinateEsymmPolynomial t (q + 1) =
      deletedCoordinateEsymmPolynomial t (q + 1) i +
        MvPolynomial.X i * deletedCoordinateEsymmPolynomial t q i := by sorry
