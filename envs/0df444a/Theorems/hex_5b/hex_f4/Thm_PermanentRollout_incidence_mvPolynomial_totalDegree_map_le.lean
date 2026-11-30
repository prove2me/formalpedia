-- Prove2me | Theorems.hex_5b.hex_f4.Thm_PermanentRollout_incidence_mvPolynomial_totalDegree_map_le
-- name    : PermanentRollout.incidence_mvPolynomial_totalDegree_map_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.173076+00:00
-- url     : https://prove2.me/theorems/5bf45f39-44d9-4c6b-83ad-936fd37d7b9e
-- title:
--   PermanentRollout.incidence_mvPolynomial_totalDegree_map_le
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.incidence_mvPolynomial_totalDegree_map_le
    {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (g : MvPolynomial σ R) :
    (MvPolynomial.map f g).totalDegree ≤ g.totalDegree := by sorry
