-- Prove2me | Theorems.hex_90.hex_d3.Thm_GlobalTheory_MomN_MahlerProd_split_single_inr
-- name    : GlobalTheory.MomN.MahlerProd.split_single_inr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:46.141806+00:00
-- url     : https://prove2.me/theorems/90d3062d-f37a-5986-a6ca-9eb7f0f4ee8d
-- title:
--   Mahler Prod: split single inr
-- statement:
--   The Mahler Prod construction uses the split single inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L174-L179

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

theorem GlobalTheory.MomN.MahlerProd.split_single_inr (e : κ ⊕ κ →₀ ℕ) (i : κ) :
    Finsupp.sumFinsuppAddEquivProdFinsupp (e + Finsupp.single (Sum.inr i) 1) =
      ((Finsupp.sumFinsuppAddEquivProdFinsupp e).1, (Finsupp.sumFinsuppAddEquivProdFinsupp e).2 + Finsupp.single i 1) := by sorry
