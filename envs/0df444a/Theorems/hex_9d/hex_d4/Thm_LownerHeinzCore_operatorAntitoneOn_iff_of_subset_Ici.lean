-- Prove2me | Theorems.hex_9d.hex_d4.Thm_LownerHeinzCore_operatorAntitoneOn_iff_of_subset_Ici
-- name    : LownerHeinzCore.operatorAntitoneOn_iff_of_subset_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:28.529945+00:00
-- url     : https://prove2.me/theorems/9dd42242-7bc0-5ae9-beb0-c104fbcb873c
-- title:
--   Lowner Heinz Core: operator Antitone On iff of subset Ici
-- statement:
--   On a set `s ⊆ [0, ∞)` the self-adjointness hypotheses in `OperatorAntitoneOn` are
--   equivalent to the previous nonnegativity-based formulation.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L361-L371
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L361-L371

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.operatorAntitoneOn_iff_of_subset_Ici {s : Set ℝ} (hs : s ⊆ Set.Ici (0 : ℝ))
    (f : ℝ → ℝ) :
    OperatorAntitoneOn (𝓐 := 𝓐) s f ↔
      ∀ ⦃A B : 𝓐⦄, 0 ≤ A → 0 ≤ B → B ≤ A →
        spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → cfcR f A ≤ cfcR f B := by sorry
