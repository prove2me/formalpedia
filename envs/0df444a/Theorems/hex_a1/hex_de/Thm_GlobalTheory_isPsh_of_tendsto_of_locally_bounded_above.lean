-- Prove2me | Theorems.hex_a1.hex_de.Thm_GlobalTheory_isPsh_of_tendsto_of_locally_bounded_above
-- name    : GlobalTheory.isPsh_of_tendsto_of_locally_bounded_above
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:09.948111+00:00
-- url     : https://prove2.me/theorems/a1ded27e-9c1d-4329-8eae-3966a70064b1
-- title:
--   Global Theory: is Psh of tendsto of locally bounded above
-- statement:
--   The Global Theory construction uses the is Psh of tendsto of locally bounded above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshLimitIsPsh.lean#L12-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshLimitIsPsh.lean#L12-L107

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Filter Topology Real

theorem GlobalTheory.isPsh_of_tendsto_of_locally_bounded_above :
    ∀ (D : ℕ) (U : Set (Fin D → ℂ)) (φ : (Fin D → ℂ) → ℝ) (ψ : ℕ → (Fin D → ℂ) → ℝ)
      (V : ℕ → Set (Fin D → ℂ)), IsOpen U → UpperSemicontinuousOn φ U →
      (∀ n, ReciprocityTheory.AnForm.A.IsPsh (V n) (ψ n)) →
      (∀ K : Set (Fin D → ℂ), IsCompact K → K ⊆ U → ∃ N : ℕ, ∃ M : ℝ, ∀ n, N ≤ n →
        K ⊆ V n ∧ ∀ z ∈ K, ψ n z ≤ M) →
      (∀ z ∈ U, Filter.Tendsto (fun n => ψ n z) Filter.atTop (nhds (φ z))) →
      ReciprocityTheory.AnForm.A.IsPsh U φ := by sorry
