-- Prove2me | Theorems.hex_c1.hex_76.Thm_GlobalTheory_T_heckeWeightTwoKernelPhi_line_continuous_integrable
-- name    : GlobalTheory.T.heckeWeightTwoKernelPhi_line_continuous_integrable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T20:46:18.393802+00:00
-- url     : https://prove2.me/theorems/c176471c-5798-4c2b-8c12-08ab23ce2bae
-- title:
--   T: hecke Weight Two Kernel Phi line continuous integrable
-- statement:
--   The T construction uses the hecke Weight Two Kernel Phi line continuous integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeWeightTwoKernelPhiLineContinuousIntegrableStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeWeightTwoKernelPhiLineContinuousIntegrableStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeWeightTwoKernelPhiLineContinuousIntegrable
import Mathlib
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_92.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeWeightTwoKernelPhiLineContinuousIntegrableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeWeightTwoKernelPhi_line_continuous_integrable : ∀ (σ : ℂ), 0 < σ.re → ∀ (y : ℝ), y ≠ 0 → Continuous (fun t : ℝ => GlobalTheory.HeckeTwo.phi σ ((t : ℂ) + (y : ℂ) * Complex.I)) ∧ MeasureTheory.Integrable (fun t : ℝ => GlobalTheory.HeckeTwo.phi σ ((t : ℂ) + (y : ℂ) * Complex.I)) := by sorry
