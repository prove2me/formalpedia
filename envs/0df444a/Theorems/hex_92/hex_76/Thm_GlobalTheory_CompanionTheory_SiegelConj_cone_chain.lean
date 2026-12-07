-- Prove2me | Theorems.hex_92.hex_76.Thm_GlobalTheory_CompanionTheory_SiegelConj_cone_chain
-- name    : GlobalTheory.CompanionTheory.SiegelConj.cone_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:31.53409+00:00
-- url     : https://prove2.me/theorems/927683a0-92f9-5390-ab65-c3ab4612da59
-- title:
--   Siegel Conj: cone chain
-- statement:
--   The Siegel Conj construction uses the cone chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L122-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L122-L142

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

theorem GlobalTheory.CompanionTheory.SiegelConj.cone_chain {r : ℕ} {c : ℝ} (hc : 0 < c) {t : Fin r → ℝ} (ht : t ∈ cone r c) (k : ℕ) :
    ∀ i j : Fin r, j.val = i.val + k → t j ≤ max 1 c⁻¹ ^ k * t i := by sorry
