-- Prove2me | Theorems.hex_4c.hex_60.Thm_GlobalTheory_CompanionTheory_RCalc_trace_conj
-- name    : GlobalTheory.CompanionTheory.RCalc.trace_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:23:15.432805+00:00
-- url     : https://prove2.me/theorems/4c605a1f-946a-51f8-af6b-38003c6c4186
-- title:
--   RCalc: trace conj
-- statement:
--   The RCalc construction uses the trace conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L235-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L235-L253

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {A : Type*} [Ring A] [Algebra ℂ A] {D : Mat n →+ A}

theorem GlobalTheory.CompanionTheory.RCalc.trace_conj (S S' : Matrix (Fin n) (Fin n) ℂ) (h : S' * S = 1) (M : Matrix (Fin n) (Fin n) A) :
    ∑ a, ((S.map (algebraMap ℂ A)) * M * (S'.map (algebraMap ℂ A))) a a = ∑ a, M a a := by sorry
