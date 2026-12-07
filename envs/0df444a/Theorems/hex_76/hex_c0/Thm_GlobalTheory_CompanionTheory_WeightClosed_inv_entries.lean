-- Prove2me | Theorems.hex_76.hex_c0.Thm_GlobalTheory_CompanionTheory_WeightClosed_inv_entries
-- name    : GlobalTheory.CompanionTheory.WeightClosed.inv_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:11.389678+00:00
-- url     : https://prove2.me/theorems/76c0cd3a-7546-57bd-bae2-1de8a6fce09d
-- title:
--   Weight Closed: inv entries
-- statement:
--   The Weight Closed construction uses the inv entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorExplicitFormula.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorExplicitFormula.lean#L22-L28

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightClosed

theorem GlobalTheory.CompanionTheory.WeightClosed.inv_entries (h : M22) :
    ((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = ((Matrix.of h).det)⁻¹ * h 1 1 ∧
    ((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(((Matrix.of h).det)⁻¹ * h 0 1) ∧
    ((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(((Matrix.of h).det)⁻¹ * h 1 0) ∧
    ((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = ((Matrix.of h).det)⁻¹ * h 0 0 := by sorry
