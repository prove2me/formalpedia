-- Prove2me | Theorems.hex_b4.hex_2f.Thm_LeeHildebrand2026_pricing_infeasible_of_undominated_subset
-- name    : LeeHildebrand2026.pricing_infeasible_of_undominated_subset
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:25:03.569045+00:00
-- url     : https://prove2.me/theorems/b42fe6a5-1efc-50ef-b75b-4640c8d76890
-- title:
--   If U is contained in S, the pricing problem is infeasible
-- statement:
--   If every strategy that is not strictly dominated by a mixed strategy is sampled, then the pricing problem PR(S) has no feasible solution.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 4, Proposition prop:undominated (the 'if' direction)

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem pricing_infeasible_of_undominated_subset {a b : ℕ} (M : Fin a → Fin b → ℝ)
    (S : Finset (Fin a)) (hU : ∀ x, ¬ StrictlyDominated M x → x ∈ S) :
    ¬ PricingFeasible M S := by sorry

end LeeHildebrand2026
