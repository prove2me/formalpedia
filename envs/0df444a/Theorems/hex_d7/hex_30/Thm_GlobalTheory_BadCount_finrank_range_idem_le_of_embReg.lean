-- Prove2me | Theorems.hex_d7.hex_30.Thm_GlobalTheory_BadCount_finrank_range_idem_le_of_embReg
-- name    : GlobalTheory.BadCount.finrank_range_idem_le_of_embReg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:27:26.685984+00:00
-- url     : https://prove2.me/theorems/d730c0ef-6805-5e8f-85e6-e0d46ab09b6d
-- title:
--   Bad Count: finrank range idem le of emb Reg
-- statement:
--   The Bad Count construction uses the finrank range idem le of emb Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeIdempotentLeOfEmbedsInRegular.lean#L8-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeIdempotentLeOfEmbedsInRegular.lean#L8-L57

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_52.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebraStatement
import Definitions.hex_76.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeIdempotentLeOfEmbedsInRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount

theorem GlobalTheory.BadCount.finrank_range_idem_le_of_embReg : ∀ (K Γ V : Type) [Field K] [CharZero K] [Group Γ] [Finite Γ] [AddCommGroup V]
    [Module K V] (ρ : Representation K Γ V) (H : Subgroup Γ) (n : ℕ), EmbReg ρ H n → ∀ a : MonoidAlgebra K Γ,
    (∀ g, a.coeff g ≠ 0 → g ∈ H) → a * a = a → ∃ r : ℕ, (r : K) = (Nat.card H : K) * a.coeff 1 ∧
      finrank K (LinearMap.range (ρ.asAlgebraHom a)) ≤ n * r := by sorry
