-- Prove2me | Theorems.hex_c2.hex_b9.Thm_LeeHildebrand2026_ex1_nopure_a
-- name    : LeeHildebrand2026.ex1_nopure_a
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:20.046098+00:00
-- url     : https://prove2.me/theorems/c2b9d74f-240a-576f-bfd1-d7211ebddce5
-- title:
--   Proposition nopure (a): no unsampled strategy is ever as good
-- statement:
--   At S = {t2, t3} x {t2, t3}, against every mixed strategy of the opponent supported on the sample, every unsampled strategy of either player earns strictly less than some sampled strategy.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3.2, Proposition prop:nopure (a)

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex1_nopure_a :
    (∀ y : Fin 4 → ℝ, IsMixed y → SupportedOn y {2, 3} →
      ∀ i, i ∉ ({2, 3} : Finset (Fin 4)) → ∃ s ∈ ({2, 3} : Finset (Fin 4)),
        rowPay ex1A i y < rowPay ex1A s y) ∧
    (∀ x : Fin 4 → ℝ, IsMixed x → SupportedOn x {2, 3} →
      ∀ j, j ∉ ({2, 3} : Finset (Fin 4)) → ∃ s ∈ ({2, 3} : Finset (Fin 4)),
        rowPay (fun j i => ex1B i j) j x < rowPay (fun j i => ex1B i j) s x) := by sorry

end LeeHildebrand2026
