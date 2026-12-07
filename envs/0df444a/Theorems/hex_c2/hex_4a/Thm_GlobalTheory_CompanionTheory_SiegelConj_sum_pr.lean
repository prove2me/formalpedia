-- Prove2me | Theorems.hex_c2.hex_4a.Thm_GlobalTheory_CompanionTheory_SiegelConj_sum_pr
-- name    : GlobalTheory.CompanionTheory.SiegelConj.sum_pr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:25:37.424696+00:00
-- url     : https://prove2.me/theorems/c24af8e8-08d5-5bf6-815e-1549d9c7e2b4
-- title:
--   Siegel Conj: sum pr
-- statement:
--   The Siegel Conj construction uses the sum pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L46-L53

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

theorem GlobalTheory.CompanionTheory.SiegelConj.sum_pr (X Y : Matrix (Fin n) (Fin r) R) (X' Y' : Matrix (Fin r) (Fin n) R) :
    ∑ α, pr X Y X' Y' α = 1 := by sorry
