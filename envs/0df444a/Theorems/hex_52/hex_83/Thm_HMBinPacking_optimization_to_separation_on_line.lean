-- Prove2me | Theorems.hex_52.hex_83.Thm_HMBinPacking_optimization_to_separation_on_line
-- name    : HMBinPacking.optimization_to_separation_on_line
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:40:44.935069+00:00
-- url     : https://prove2.me/theorems/5283014e-af70-49c2-9b1c-45c7ff172e5b
-- title:
--   Implement strong separation on a line with two optimization calls
-- statement:
--   A single Boolean-stack oracle Turing machine strongly separates a rational query on a convex subset of the real line using only objectives +1 and −1. Its number of steps is polynomial in the bit length of the input and the two endpoint answers, its query cap is seven bits, and it emits the full separating inequality on the output stack.
-- source:
--   Koana and Kumabe, High-Multiplicity Bin Packing is FPT, Lemma 6, dimension one.

import Mathlib
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
import Definitions.hex_45.hex_18.Def_HMBinPacking_OracleMachine

open ExponomialAssortment.FPTAS (encodeNat encodeRat)

namespace HMBinPacking

theorem optimization_to_separation_on_line :
    ∃ (OM : HMBinPacking.OracleMachine) (p : Polynomial ℕ),
      ∀ (v : ℕ) (Q : Set (Fin 1 → ℝ)), Convex ℝ Q → ∀ O : List Bool → List Bool,
      (∀ u : Fin 1 → ℚ, HMBinPacking.IsOptAnswer Q u (O (HMBinPacking.encVec u))) →
      ∀ y : Fin 1 → ℚ,
        let input := encodeNat 1 ++ encodeNat v ++ HMBinPacking.encVec y
        let S := input.length + (O (encodeRat 1)).length + (O (encodeRat (-1))).length + 32
        ∃ w : List Bool, HMBinPacking.ORunsWithin OM O input w (p.eval S) 7 ∧
          HMBinPacking.IsSepAnswer Q y w ∧ w.length ≤ S := by sorry

end HMBinPacking
