-- Prove2me | Theorems.hex_54.hex_fe.Thm_PvsNP_sparse_graft_preserves_input
-- name    : PvsNP.sparse_graft_preserves_input
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:26:39.184018+00:00
-- url     : https://prove2.me/theorems/54fe5e78-b40d-4bc7-b328-b4b07855d825
-- title:
--   Sparse linear grafts preserve inputs when their local outputs agree
-- statement:
--   Consider a linear map with no nonzero vector in its kernel supported on at most t coordinates. Splice a donor into at most t input positions. Suppose the resulting linear output equals the source output off designated output positions and equals the donor output on them. If the donor and source outputs agree there, then the spliced input values equal the source values.
-- source:
--   The local donor step in a two-port one-work-tape lower bound for linear digest computation.

import Mathlib

theorem PvsNP.sparse_graft_preserves_input {F I J : Type*}
    [Field F] [Fintype I] [DecidableEq I] [DecidableEq F]
    (observe : (I → F) →ₗ[F] (J → F)) (inputSlots : Finset I) (outputSlots : Finset J)
    (base donor : I → F)
    (noSparse : ∀ change, observe change = 0 → hammingNorm change ≤ inputSlots.card → change = 0)
    (sameLocal : ∀ j ∈ outputSlots, observe donor j = observe base j)
    (graftActive : ∀ j ∈ outputSlots,
      observe (fun i => if i ∈ inputSlots then donor i else base i) j = observe donor j)
    (graftInactive : ∀ j ∉ outputSlots,
      observe (fun i => if i ∈ inputSlots then donor i else base i) j = observe base j) :
    ∀ i ∈ inputSlots, donor i = base i := by sorry
