-- Prove2me | Theorems.hex_87.hex_c7.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dL_smul
-- name    : GlobalTheory.CompanionTheory.RealMult.Short.dL_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:08:19.600132+00:00
-- url     : https://prove2.me/theorems/87c77532-4e88-5164-9620-0f1d93f85ca5
-- title:
--   Short: d L smul
-- statement:
--   The Short construction uses the d L smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L21-L22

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

theorem GlobalTheory.CompanionTheory.RealMult.Short.dL_smul (c : ℝ) (u w : Fin n → ℝ) : dot (c • u) w = c * dot u w := by sorry
