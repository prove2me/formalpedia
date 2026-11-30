-- Prove2me | Theorems.hex_98.hex_1a.Thm_GlobalTheory_EvenTheta_Double_evenTheta_double_translate_mul
-- name    : GlobalTheory.EvenTheta.Double.evenTheta_double_translate_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:20.11957+00:00
-- url     : https://prove2.me/theorems/981a10eb-4985-57d4-8afe-25109a1b0528
-- title:
--   Double: even Theta double translate mul
-- statement:
--   The Double construction uses the even Theta double translate mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvenThetaDoubleTranslateMul.lean#L49-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvenThetaDoubleTranslateMul.lean#L49-L75

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_13.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaDoubleTranslateMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.EvenTheta GlobalTheory.EvenTheta.Double
variable {Λ : AddSubgroup ℂ}

theorem GlobalTheory.EvenTheta.Double.evenTheta_double_translate_mul : ∀ Λ : AddSubgroup ℂ, IsLat Λ → ∀ t₀ : ℂ, t₀ ∉ Λ → 2 * t₀ ∈ Λ → ∀ s, s ∉ Λ → ∀ z, U1 Λ s (sgStar Λ) 0 ^ 2 * (U1 Λ (2 * s) (GL3Theta.th0 Λ t₀) z * GL3Theta.th0 Λ t₀ z) = U1 Λ s (sgStar Λ) 0 ^ 2 * U1 Λ s (GL3Theta.th0 Λ t₀) 0 ^ 2 * U1 Λ s (GL3Theta.th0 Λ t₀) z ^ 2 + (U1 Λ (2 * s) (GL3Theta.th0 Λ t₀) 0 - U1 Λ s (GL3Theta.th0 Λ t₀) 0 ^ 4) * U1 Λ s (sgStar Λ) z ^ 2 := by sorry
