-- Prove2me | Theorems.hex_72.hex_3a.Thm_GlobalTheory_CompanionTheory_HarmCone_sg_cases
-- name    : GlobalTheory.CompanionTheory.HarmCone.sg_cases
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:38:46.902672+00:00
-- url     : https://prove2.me/theorems/723a7b1c-ff22-51c2-a8d6-a8a2b57568b3
-- title:
--   Harm Cone: sg cases
-- statement:
--   The Harm Cone construction uses the sg cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealFirstNilpotent.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealFirstNilpotent.lean#L24-L27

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

theorem GlobalTheory.CompanionTheory.HarmCone.sg_cases (lev : Fin n → ℕ) (a b : Fin n) :
    sg lev a b = 1 ∨ sg lev a b = 0 ∨ sg lev a b = -1 := by sorry
