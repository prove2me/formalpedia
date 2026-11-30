-- Prove2me | Theorems.hex_7b.hex_28.Thm_GlobalTheory_MomN_MahlerProd_mahler_eq
-- name    : GlobalTheory.MomN.MahlerProd.mahler_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:00:26.209804+00:00
-- url     : https://prove2.me/theorems/7b28693b-7c15-48ba-8541-34dff7b1903e
-- title:
--   Mahler Prod: mahler eq
-- statement:
--   The Mahler Prod construction uses the mahler eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L152-L153

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {κ : Type} [Fintype κ]
open MvPolynomial

theorem GlobalTheory.MomN.MahlerProd.mahler_eq (v : κ → V) (f : V → ℂ) (n : κ → ℕ) : mahler v f n = LJ v f (Pn n) := by sorry
