-- Prove2me | Theorems.hex_b3.hex_92.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_cnt_le_card
-- name    : GlobalTheory.CompanionTheory.CFin.Ratio.cnt_le_card
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:14:30.395472+00:00
-- url     : https://prove2.me/theorems/b3923e4c-820a-50a4-a408-3a06ab4b3228
-- title:
--   Ratio: cnt le card
-- statement:
--   The Ratio construction uses the cnt le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeepConeWeightRatioBound.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeepConeWeightRatioBound.lean#L153-L155

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}

theorem GlobalTheory.CompanionTheory.CFin.Ratio.cnt_le_card (S : Finset (Fin r)) (i : Fin r) : cnt S i ≤ S.card := by sorry
