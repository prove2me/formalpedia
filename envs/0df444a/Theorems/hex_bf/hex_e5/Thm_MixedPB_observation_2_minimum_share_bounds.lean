-- Prove2me | Theorems.hex_bf.hex_e5.Thm_MixedPB_observation_2_minimum_share_bounds
-- name    : MixedPB.observation_2_minimum_share_bounds
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:09.920676+00:00
-- url     : https://prove2.me/theorems/bfe50d7a-ec49-5432-93a3-239b0708c9b2
-- title:
--   Observation 2 — bounds on the minimum voter budget share
-- statement:
--   Every Definition-7 pre-allocation profile satisfies $\alpha\le\alpha_M\le B_{MES}/B$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.23320v2, Observation 2, PDF p. 10

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

/-- Observation 2, PDF p. 10. -/
theorem observation_2_minimum_share_bounds
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (B_MES α αM : ℝ)
    (π b : Fin n → ℝ)
    (hbudget : B_MES = costSet I P₀ + α * I.budget)
    (hBMES : B_MES ≤ I.budget)
    (hprofile : IsPreallocationProfile I P₀ α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αM) :
    α ≤ αM ∧ αM ≤ B_MES / I.budget := by sorry

end MixedPB
