-- Prove2me | Theorems.hex_78.hex_ef.Thm_GlobalTheory_CompanionTheory_RealMult_Short_dL_sub
-- name    : GlobalTheory.CompanionTheory.RealMult.Short.dL_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:07:39.458137+00:00
-- url     : https://prove2.me/theorems/78ef884e-822f-56d1-baea-37e9951d5048
-- title:
--   Short: d L sub
-- statement:
--   The Short construction uses the d L sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean#L18-L19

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

theorem GlobalTheory.CompanionTheory.RealMult.Short.dL_sub (u v w : Fin n → ℝ) : dot (u - v) w = dot u w - dot v w := by sorry
