-- Prove2me | Theorems.hex_9a.hex_6f.Thm_GlobalTheory_GLq_HCFrobWeight_exists_irr_hc_thetaInv
-- name    : GlobalTheory.GLq.HCFrobWeight.exists_irr_hc_thetaInv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:39:02.322242+00:00
-- url     : https://prove2.me/theorems/9a6f33c5-11ec-5b2c-ae85-0bd536c79f52
-- title:
--   HCFrob Weight: exists irr hc theta Inv
-- statement:
--   The HCFrob Weight construction uses the exists irr hc theta Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrrHarishChandraInductionThetaInvDet.lean#L96-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrrHarishChandraInductionThetaInvDet.lean#L96-L119

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocity
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEq
import Definitions.hex_18.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrrHarishChandraInductionThetaInvDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HCFrobWeight
open scoped Classical

theorem GlobalTheory.GLq.HCFrobWeight.exists_irr_hc_thetaInv : ∀ (g : ℕ) [Fact g.Prime] (n : ℕ) (ψ : Gn g (n + 1) → ℂ), IsIrr ψ → ∀ θ : (ZMod g)ˣ →* ℂˣ,
    (∑ x : Gn g 1, ((θ (Matrix.GeneralLinearGroup.det x) : ℂˣ) : ℂ) * res n 1 ψ 1 x ≠ 0 →
      ∃ σ : Gn g n → ℂ, IsIrr σ ∧
        ip ψ (hc n 1 σ (fun y : Gn g 1 => ((θ⁻¹ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ)) (n + 1)) ≠ 0) ∧
    (∑ x : Gn g 1, ((θ (Matrix.GeneralLinearGroup.det x) : ℂˣ) : ℂ) * res 1 n ψ x 1 ≠ 0 →
      ∃ σ : Gn g n → ℂ, IsIrr σ ∧
        ip ψ (hc 1 n (fun y : Gn g 1 => ((θ⁻¹ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ)) σ (n + 1)) ≠ 0) := by sorry
