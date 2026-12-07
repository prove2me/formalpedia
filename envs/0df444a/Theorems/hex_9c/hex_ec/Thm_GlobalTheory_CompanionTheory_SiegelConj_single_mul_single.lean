-- Prove2me | Theorems.hex_9c.hex_ec.Thm_GlobalTheory_CompanionTheory_SiegelConj_single_mul_single
-- name    : GlobalTheory.CompanionTheory.SiegelConj.single_mul_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:24:28.755537+00:00
-- url     : https://prove2.me/theorems/9cecfcea-83cf-54e2-a998-d14982789d12
-- title:
--   Siegel Conj: single mul single
-- statement:
--   The Siegel Conj construction uses the single mul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L75-L78

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj
variable {R : Type} [CommRing R] {n r : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelConj.single_mul_single {M : Matrix (Fin r) (Fin r) R} {i j : Fin r} (h : M i j = 0) :
    (Matrix.single i i (1 : R)) * M * Matrix.single j j (1 : R) = 0 := by sorry
