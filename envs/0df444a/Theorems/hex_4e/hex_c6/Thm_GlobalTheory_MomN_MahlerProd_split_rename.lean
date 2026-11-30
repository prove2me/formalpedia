-- Prove2me | Theorems.hex_4e.hex_c6.Thm_GlobalTheory_MomN_MahlerProd_split_rename
-- name    : GlobalTheory.MomN.MahlerProd.split_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:38.288688+00:00
-- url     : https://prove2.me/theorems/4ec67ce3-8228-4cc3-8916-915a1b52d713
-- title:
--   Mahler Prod: split rename
-- statement:
--   The Mahler Prod construction uses the split rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L259-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L259-L265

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
open MvPolynomial
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.MomN.MahlerProd.split_rename (a b : κ →₀ ℕ) :
    Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.mapDomain Sum.inl a + Finsupp.mapDomain Sum.inr b) = (a, b) := by sorry
