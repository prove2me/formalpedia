-- Prove2me | Theorems.hex_4a.hex_20.Thm_GlobalTheory_PMonE_generalLemma_allOrders
-- name    : GlobalTheory.PMonE.generalLemma_allOrders
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T18:39:32.60387+00:00
-- url     : https://prove2.me/theorems/4a20f4b5-1fad-4811-aff5-d756857c6235
-- title:
--   PMon E: general Lemma all Orders
-- statement:
--   The PMon E construction uses the general Lemma all Orders property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdditiveSystemGeneralLemmaAllOrders.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdditiveSystemGeneralLemmaAllOrders.lean#L11-L15

import Mathlib
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_6d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdditiveSystemSurjectivityAndCountOrderZeroStatement
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdditiveSystemGeneralLemmaOrderOneStatement
import Definitions.hex_de.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdditiveSystemIntegralSurjectivityOfOneStatement
import Definitions.hex_51.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdditiveSystemIntegralSolutionCountOfOrderOneStatement
import Definitions.hex_a1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdditiveSystemGeneralLemmaAllOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMonE
open GlobalTheory

theorem GlobalTheory.PMonE.generalLemma_allOrders : ∀ N : ℕ, GLOnto N ∧ GLCount N := by sorry
