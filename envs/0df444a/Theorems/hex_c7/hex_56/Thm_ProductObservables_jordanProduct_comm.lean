-- Prove2me | Theorems.hex_c7.hex_56.Thm_ProductObservables_jordanProduct_comm
-- name    : ProductObservables.jordanProduct_comm
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:07:54.470892+00:00
-- url     : https://prove2.me/theorems/c7565336-5832-5848-8469-0d225f14f290
-- title:
--   Jordan product is commutative
-- statement:
--   The Jordan product is commutative: A∘B = B∘A. The canonical product of observables is symmetric.
-- source:
--   https://assumptionsofphysics.org/problems/012-ProductOfObservables

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs

namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem jordanProduct_comm (A B : Matrix n n ℂ) :
    jordanProduct A B = jordanProduct B A := by sorry
end ProductObservables
