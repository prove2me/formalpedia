-- Prove2me | Theorems.hex_ca.hex_6e.Thm_GlobalTheory_UHContSmooth_smoothOnH_of_continuousOn
-- name    : GlobalTheory.UHContSmooth.smoothOnH_of_continuousOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:12.650131+00:00
-- url     : https://prove2.me/theorems/ca6ed233-04b1-5ab6-b35f-6b779afbde29
-- title:
--   UHCont Smooth: smooth On H of continuous On
-- statement:
--   The UHCont Smooth construction uses the smooth On H of continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousRepSmoothOnUH.lean#L213-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousRepSmoothOnUH.lean#L213-L220

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.UHContSmooth
variable {n : ℕ}

theorem GlobalTheory.UHContSmooth.smoothOnH_of_continuousOn : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (H : Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ → Matrix ι ι ℂ), H * H = 1 → ρ 1 = 1 →
    (∀ g ∈ PI.UpqRep.UH H, ∀ h ∈ PI.UpqRep.UH H, ρ (g * h) = ρ g * ρ h) →
    (∀ i j, ContinuousOn (fun g => ρ g i j) (PI.UpqRep.UH H)) →
    ∀ i j, PI.UpqRep.SmoothOnH H (fun g => ρ g i j) := by sorry
