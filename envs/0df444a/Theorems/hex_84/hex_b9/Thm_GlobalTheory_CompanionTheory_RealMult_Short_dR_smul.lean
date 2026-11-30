-- Prove2me | Theorems.hex_84.hex_b9.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dR_smul
-- name    : GlobalTheory.CompanionTheory.RealMult.Short.dR_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:07:11.566974+00:00
-- url     : https://prove2.me/theorems/84b93da3-a0ab-5077-9e24-05479b37a6d5
-- title:
--   Short: d R smul
-- statement:
--   The Short construction uses the d R smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L33-L34

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Short
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot nsq)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealMult.Short.dR_smul (c : ℝ) (u w : Fin n → ℝ) : dot u (c • w) = c * dot u w := by sorry
