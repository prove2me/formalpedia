-- Prove2me | Theorems.hex_ac.hex_a0.Thm_GlobalTheory_SnMass_VolN_Covol_sum_fin_quad
-- name    : GlobalTheory.SnMass.VolN.Covol.sum_fin_quad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:10:59.827442+00:00
-- url     : https://prove2.me/theorems/aca0b297-894e-4902-826e-e0bdc95d8176
-- title:
--   Covol: sum fin quad
-- statement:
--   The Covol construction uses the sum fin quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalBlockCovolumesProd.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalBlockCovolumesProd.lean#L38-L44

import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockCovolumesProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.Covol

theorem GlobalTheory.SnMass.VolN.Covol.sum_fin_quad (r : ℕ) (c₀ c₁ c₂ : ℝ) :
    ∑ a : Fin r, (c₀ + c₁ * ((a : ℕ) : ℝ) + c₂ * ((a : ℕ) : ℝ) ^ 2) =
      c₀ * r + c₁ * (r * (r - 1) / 2) + c₂ * ((r - 1) * r * (2 * r - 1) / 6) := by sorry
