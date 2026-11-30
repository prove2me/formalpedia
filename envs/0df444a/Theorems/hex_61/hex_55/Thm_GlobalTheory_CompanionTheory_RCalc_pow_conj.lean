-- Prove2me | Theorems.hex_61.hex_55.Thm_GlobalTheory_CompanionTheory_RCalc_pow_conj
-- name    : GlobalTheory.CompanionTheory.RCalc.pow_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:56.158183+00:00
-- url     : https://prove2.me/theorems/61558014-bd4c-5b74-b77c-908506103f9a
-- title:
--   RCalc: pow conj
-- statement:
--   The RCalc construction uses the pow conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L225-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjSingleApply.lean#L225-L233

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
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

theorem GlobalTheory.CompanionTheory.RCalc.pow_conj {R : Type*} [Ring R] {T r S S' : R} (h : T * r = r * (S * T * S')) (h1 : S' * S = 1) (h2 : S * S' = 1)
    (m : ℕ) : T ^ m * r = r * (S * T ^ m * S') := by sorry
