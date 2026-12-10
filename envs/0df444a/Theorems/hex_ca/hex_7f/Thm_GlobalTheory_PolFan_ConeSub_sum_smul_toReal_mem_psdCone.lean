-- Prove2me | Theorems.hex_ca.hex_7f.Thm_GlobalTheory_PolFan_ConeSub_sum_smul_toReal_mem_psdCone
-- name    : GlobalTheory.PolFan.ConeSub.sum_smul_toReal_mem_psdCone
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:50:04.987485+00:00
-- url     : https://prove2.me/theorems/ca7f1ea2-efe0-58dd-b63a-e24e91d4f942
-- title:
--   Cone Sub: sum smul to Real mem psd Cone
-- statement:
--   The Cone Sub construction uses the sum smul to Real mem psd Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonnegSumSmulIntBilinFormToRealMemPsdCone.lean#L30-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonnegSumSmulIntBilinFormToRealMemPsdCone.lean#L30-L158

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.ConeSub

theorem GlobalTheory.PolFan.ConeSub.sum_smul_toReal_mem_psdCone : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (X : Type)
    [AddCommGroup X] [Module O X] [Module.Finite O X] (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ),
    (∀ i, γ i ∈ balForms bar X) → (∀ i y, 0 ≤ γ i y y) → (∀ i, 0 ≤ c i) →
    ∑ i, c i • toReal (γ i) ∈ psdCone bar X := by sorry
