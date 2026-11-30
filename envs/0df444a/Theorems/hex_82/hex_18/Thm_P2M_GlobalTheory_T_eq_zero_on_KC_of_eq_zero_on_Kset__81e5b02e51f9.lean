-- Prove2me | Theorems.hex_82.hex_18.Thm_P2M_GlobalTheory_T_eq_zero_on_KC_of_eq_zero_on_Kset__81e5b02e51f9
-- name    : P2M_GlobalTheory_T_eq_zero_on_KC_of_eq_zero_on_Kset__81e5b02e51f9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:56.832389+00:00
-- url     : https://prove2.me/theorems/8218093e-6abc-588d-96ab-1773a04bb571
-- title:
--   P2 M Global Theory T eq zero on KC of eq zero on Kset  81e5b02e51f9: P2 M Global Theory T eq zero on KC of eq zero on Kset  81e5b02e51f9
-- statement:
--   The P2 M Global Theory T eq zero on KC of eq zero on Kset  81e5b02e51f9 construction uses the P2 M Global Theory T eq zero on KC of eq zero on Kset  81e5b02e51f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqZeroOnKCOfEqZeroOnKsetStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqZeroOnKCOfEqZeroOnKsetStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqZeroOnKCOfEqZeroOnKset
import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_8a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqZeroOnKCOfEqZeroOnKsetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_eq_zero_on_KC_of_eq_zero_on_Kset__81e5b02e51f9 : ∀ (n : ℕ) (ε : Fin n → Bool) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (F : Matrix (Fin n) (Fin n) ℂ → E), DifferentiableOn ℂ (fun y : Fin n → Fin n → ℂ => F (Matrix.of y)) {y | Matrix.of y ∈ GlobalTheory.Dec.KC ε} → (∀ k ∈ Formalism.REAL.Kset ε, F k = 0) → ∀ y ∈ GlobalTheory.Dec.KC ε, F y = 0 := by sorry

alias «GlobalTheory».«T».«eq_zero_on_KC_of_eq_zero_on_Kset'» := P2M_GlobalTheory_T_eq_zero_on_KC_of_eq_zero_on_Kset__81e5b02e51f9
