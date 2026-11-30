-- Prove2me | Theorems.hex_d7.hex_ce.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dL_add
-- name    : GlobalTheory.CompanionTheory.RealMult.Short.dL_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:08:18.602915+00:00
-- url     : https://prove2.me/theorems/d7ce3948-e2d4-56cf-8f11-65b67a7e8fab
-- title:
--   Short: d L add
-- statement:
--   The Short construction uses the d L add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L15-L16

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

theorem GlobalTheory.CompanionTheory.RealMult.Short.dL_add (u v w : Fin n → ℝ) : dot (u + v) w = dot u w + dot v w := by sorry
