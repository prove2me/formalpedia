-- Prove2me | Theorems.hex_68.hex_7a.Thm_QuantumLTF_Membership_Supplement_qht_norm_error_of_projected
-- name    : QuantumLTF.Membership.Supplement.qht_norm_error_of_projected
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T17:31:11.039983+00:00
-- url     : https://prove2.me/theorems/687ac945-5d94-57b7-be57-1de0757fa81e
-- title:
--   Full-state error from projected error at equal norms
-- statement:
--   Suppose an actual state and a target state have equal norms. If the component removed by projection is orthogonal to the target state, the squared full-state error is bounded by twice the product of the target norm and the projected error. This permits using projected oscillator estimates in a circuit acting on the full quantum register.
-- source:
--   Projected oscillator estimates for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
open scoped InnerProductSpace

theorem QuantumLTF.Membership.Supplement.qht_norm_error_of_projected
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (actual target projected : E) (hn : ‖actual‖ = ‖target‖)
    (hp : ⟪target, actual - projected⟫_ℂ = 0) :
    ‖actual - target‖^2 ≤ 2*‖target‖*‖projected - target‖ := by sorry
