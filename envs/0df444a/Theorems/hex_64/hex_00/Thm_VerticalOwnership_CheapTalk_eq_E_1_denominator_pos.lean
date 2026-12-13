-- Prove2me | Theorems.hex_64.hex_00.Thm_VerticalOwnership_CheapTalk_eq_E_1_denominator_pos
-- name    : VerticalOwnership.CheapTalk.eq_E_1_denominator_pos
-- status  : Proved
-- author  : @もち
-- created : 2026-12-13T04:05:06.746949+00:00
-- url     : https://prove2.me/theorems/6400a6dc-5e84-53da-bf7e-b7db55c92212
-- title:
--   (E.1) denominator of the cheap-talk threshold is positive
-- statement:
--   Under the standing assumptions, the supplier's expected profit in the low demand state with no advance order is strictly larger at capacity $K_L$ than at $K_H$: $\pi_s(K_L\mid\mu_L,0)-\pi_s(K_H\mid\mu_L,0)>0$.
-- source:
--   Avinadav, Shamir, Partial Vertical Ownership, Capacity Investment and Information Exchange in a Supply Chain (Management Science), p. 45, Appendix E, (E.1): positivity of the numerator and denominator of the cheap-talk threshold

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting

open MeasureTheory ProbabilityTheory Filter Topology

namespace VerticalOwnership.CheapTalk

theorem eq_E_1_denominator_pos (M : Model) (hM : M.Standing) :
    0 < M.πs M.μL 0 M.KL - M.πs M.μL 0 M.KH := by sorry

end VerticalOwnership.CheapTalk
