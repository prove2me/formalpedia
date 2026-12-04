-- Prove2me | Theorems.hex_73.hex_fa.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_energy_le_e6dcdb8cf493
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_energy_le_e6dcdb8cf493
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:05:32.160484+00:00
-- url     : https://prove2.me/theorems/73fa7f8c-eab6-5046-8fc1-ebacbbebe745
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson energy le e6dcdb8cf493: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson energy le e6dcdb8cf493
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson energy le e6dcdb8cf493 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson energy le e6dcdb8cf493 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L123-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L123-L144

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_energy_le_e6dcdb8cf493 (X : Fin d → Module.End ℂ M) (a : ℝ)
    (hs : ∀ i u v, |(⟪X i u, v⟫_ℂ + ⟪u, X i v⟫_ℂ).re| ≤ a * ‖u‖ * ‖v‖) (x : M) :
    ∑ i, ‖X i x‖ ^ 2 ≤ ‖(∑ i, X i * X i) x‖ * ‖x‖ + a * (∑ i, ‖X i x‖) * ‖x‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«energy_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_energy_le_e6dcdb8cf493
