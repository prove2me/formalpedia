-- Prove2me | Theorems.hex_85.hex_d8.Thm_GlobalTheory_CompanionTheory_HarmCone_neg_abs_le_mul_sg
-- name    : GlobalTheory.CompanionTheory.HarmCone.neg_abs_le_mul_sg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:49:40.485322+00:00
-- url     : https://prove2.me/theorems/85d85fd7-3719-5c54-8566-9fac0bb8ca32
-- title:
--   Harm Cone: neg abs le mul sg
-- statement:
--   The Harm Cone construction uses the neg abs le mul sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealFirstNilpotent.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealFirstNilpotent.lean#L53-L57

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

theorem GlobalTheory.CompanionTheory.HarmCone.neg_abs_le_mul_sg (lev : Fin n → ℕ) (x : ℝ) (a b : Fin n) : -|x| ≤ x * sg lev a b := by sorry
