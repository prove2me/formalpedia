-- Prove2me | Theorems.hex_80.hex_48.Thm_GlobalTheory_T_levi_flat_separately_harmonic
-- name    : GlobalTheory.T.levi_flat_separately_harmonic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:29:06.378864+00:00
-- url     : https://prove2.me/theorems/80486447-0936-5401-815e-c45b6d44876c
-- title:
--   T: levi flat separately harmonic
-- statement:
--   The T construction uses the levi flat separately harmonic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviFlatSeparatelyHarmonicStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviFlatSeparatelyHarmonicStatement.lean#L8-L9

import Mathlib
import Definitions.hex_67.hex_27.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviFlatSeparatelyHarmonic
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c6.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviFlatSeparatelyHarmonicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_flat_separately_harmonic : ∀ (n : ℕ) (φ : (Fin n → ℂ) → ℝ) (O : Set (Fin n → ℂ)), IsOpen O → ContDiffOn ℝ ∞ φ O → (∀ z ∈ O, ∀ w, levi φ z w = 0) → ∀ z ∈ O, ∀ i, InnerProductSpace.HarmonicAt (fun t : ℂ => φ (Function.update z i t)) (z i) := by sorry
