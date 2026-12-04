-- Prove2me | Theorems.hex_c4.hex_56.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_red_all
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.red_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:14:53.611833+00:00
-- url     : https://prove2.me/theorems/c4567639-1a87-5f64-9f10-d4d1efbf902d
-- title:
--   HCD: red all
-- statement:
--   The HCD construction uses the red all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L399-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L399-L409

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {lev : Fin n → ℕ}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.red_all (hm : Monotone lev) (a : FreeAlgebra ℂ (Bool × Fin n × Fin n)) : Red lev a := by sorry
