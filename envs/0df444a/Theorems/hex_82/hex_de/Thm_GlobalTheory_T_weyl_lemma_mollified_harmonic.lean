-- Prove2me | Theorems.hex_82.hex_de.Thm_GlobalTheory_T_weyl_lemma_mollified_harmonic
-- name    : GlobalTheory.T.weyl_lemma_mollified_harmonic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:31:13.99305+00:00
-- url     : https://prove2.me/theorems/82de4830-c061-59d2-b9bf-22eaae8822a7
-- title:
--   T: weyl lemma mollified harmonic
-- statement:
--   The T construction uses the weyl lemma mollified harmonic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonicStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonicStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonic
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_a1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weyl_lemma_mollified_harmonic : ∀ (u : ℂ → ℝ), Continuous u → (∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ w : ℂ, u w * Laplacian.laplacian φ w = 0) → ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → InnerProductSpace.HarmonicOnNhd (MeasureTheory.convolution ψ u (ContinuousLinearMap.lsmul ℝ ℝ) volume) univ := by sorry
