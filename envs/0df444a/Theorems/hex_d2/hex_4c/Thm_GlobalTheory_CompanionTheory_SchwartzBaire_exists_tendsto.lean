-- Prove2me | Theorems.hex_d2.hex_4c.Thm_GlobalTheory_CompanionTheory_SchwartzBaire_exists_tendsto
-- name    : GlobalTheory.CompanionTheory.SchwartzBaire.exists_tendsto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T12:12:09.491323+00:00
-- url     : https://prove2.me/theorems/d24cbcec-4452-46e3-baa5-6d540e389382
-- title:
--   Schwartz Baire: exists tendsto
-- statement:
--   The Schwartz Baire construction uses the exists tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedFDerivSubApply.lean#L32-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedFDerivSubApply.lean#L32-L102

import Mathlib
import Definitions.hex_8c.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedFDerivSubApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff Topology Uniformity
open Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchwartzBaire
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem GlobalTheory.CompanionTheory.SchwartzBaire.exists_tendsto [CompleteSpace F] (f : ℕ → 𝓢(E, F)) (hf : CauchySeq f) :
    ∃ g : 𝓢(E, F), Tendsto f atTop (𝓝 g) := by sorry
