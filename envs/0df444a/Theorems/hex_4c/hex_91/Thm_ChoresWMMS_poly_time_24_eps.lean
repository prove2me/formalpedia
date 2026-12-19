-- Prove2me | Theorems.hex_4c.hex_91.Thm_ChoresWMMS_poly_time_24_eps
-- name    : ChoresWMMS.poly_time_24_eps
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:19.047825+00:00
-- url     : https://prove2.me/theorems/4c91cfec-bc09-5915-9312-2595fc588653
-- title:
--   Displayed result — a (24+ϵ)-WMMS allocation in polynomial time
-- statement:
--   For every constant $\epsilon>0$ there is a polynomial-time algorithm that, on every rational instance (at least one agent, positive weights, nonnegative costs), outputs a $(24+\epsilon)$-WMMS allocation.
--
--   Differences from the source:
--   - generalization: weights normalized (∑ w_i = 1, 0 < w_i < 1) and sorted w_1 ≥ ⋯ ≥ w_n → any positive rational weights in any order (I.toInstance.Valid); reason: WMMS and its approximation guarantees are invariant under scaling all weights and relabelling agents; the paper's instances are the special case
--   - encoding: 'can be computed in polynomial time' for 'any instance' (no computation model fixed) → a total function F : List Bool → List Bool with CookPvsNP.PolyTimeComputable F (one-tape Turing machine, time |x|^k + k), applied to the canonical self-delimiting binary code of a rational instance with at least one agent, whose output is the code of an allocation with the stated guarantee; the polynomial may depend on ϵ; reason: explicit machine model and input/output coding (plan decision: rational data, binary encoding, ϵ a fixed constant)
-- source:
--   arXiv:2510.06581v2, Section 4.1, p. 9

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

/-- Displayed result (arXiv:2510.06581v2, Section 4.1, p. 9): for every constant `ϵ > 0` a
`(24 + ϵ)`-WMMS allocation of any rational instance can be computed in polynomial time. -/
theorem poly_time_24_eps (ϵ : ℝ) (hϵ : 0 < ϵ) :
    ∃ F : List Bool → List Bool, CookPvsNP.PolyTimeComputable F ∧
      ∀ I : RatInstance, I.toInstance.Valid →
        ∃ A : Fin I.m → Fin (I.nPred + 1), F I.code = allocationCode A ∧
          IsApproxWMMS I.toInstance (24 + ϵ) A := by sorry

end ChoresWMMS
