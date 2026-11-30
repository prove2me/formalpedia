-- Prove2me | Theorems.hex_c5.hex_db.Thm_GlobalTheory_T_gaussian_pushforward_density
-- name    : GlobalTheory.T.gaussian_pushforward_density
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:37:14.745475+00:00
-- url     : https://prove2.me/theorems/c5db74f2-ab03-51d9-817b-a2cdafa50e71
-- title:
--   T: gaussian pushforward density
-- statement:
--   The T construction uses the gaussian pushforward density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianPushforwardDensityStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianPushforwardDensityStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianPushforwardDensity
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianPushforwardDensityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussian_pushforward_density : ∀ (ι : Type) [Fintype ι] (n : ℕ) (ε : ι → Fin n → Bool) (G : (ι → ℝ) → ℂ), Continuous G → (∀ S : Set (ι → ℝ), IsCompact S → ∫ y in (fun (y : ι → Fin n → ℂ) (v : ι) => qEps (ε v) (y v)) ⁻¹' S, ((∏ v, gauss (y v) : ℝ) : ℂ) = ∫ b in S, G b) → ∀ b : ι → ℝ, (∀ v, b v ≠ 0) → G b = ((∏ v, gaussDens (ε v) (b v) : ℝ) : ℂ) := by sorry
