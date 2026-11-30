-- Prove2me | Theorems.hex_54.hex_89.Thm_GlobalTheory_CompanionTheory_HarmCone_dsg_nonneg
-- name    : GlobalTheory.CompanionTheory.HarmCone.dsg_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:38:51.841668+00:00
-- url     : https://prove2.me/theorems/54893d47-9b16-511c-ab7d-6540f3a1d65c
-- title:
--   Harm Cone: dsg nonneg
-- statement:
--   The Harm Cone construction uses the dsg nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealFirstNilpotent.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealFirstNilpotent.lean#L70-L75

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_04.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealFirstNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HarmCone
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.HarmCone.dsg_nonneg (lev lev' : Fin n → ℕ) (x b : Fin n) :
    0 ≤ ((lev x : ℝ) - lev b) * dsg lev lev' x b := by sorry
