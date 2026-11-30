-- Prove2me | Theorems.hex_8d.hex_09.Thm_GlobalTheory_MomN_MahlerProd_split_single_inl
-- name    : GlobalTheory.MomN.MahlerProd.split_single_inl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:10.712034+00:00
-- url     : https://prove2.me/theorems/8d099320-8472-416f-9ecf-3ae9158a998a
-- title:
--   Mahler Prod: split single inl
-- statement:
--   The Mahler Prod construction uses the split single inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L167-L172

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

theorem GlobalTheory.MomN.MahlerProd.split_single_inl (e : κ ⊕ κ →₀ ℕ) (i : κ) :
    Finsupp.sumFinsuppAddEquivProdFinsupp (e + Finsupp.single (Sum.inl i) 1) =
      ((Finsupp.sumFinsuppAddEquivProdFinsupp e).1 + Finsupp.single i 1, (Finsupp.sumFinsuppAddEquivProdFinsupp e).2) := by sorry
