-- Prove2me | Theorems.hex_50.hex_58.Thm_GlobalTheory_AlgWtHW_DomLEOfSle_two_zpow_inj
-- name    : GlobalTheory.AlgWtHW.DomLEOfSle.two_zpow_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:53:38.462098+00:00
-- url     : https://prove2.me/theorems/50585977-668b-4038-aa5a-7b723a798440
-- title:
--   Dom LEOf Sle: two zpow inj
-- statement:
--   The Dom LEOf Sle construction uses the two zpow inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedB.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedB.lean#L21-L28

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.DomLEOfSle

theorem GlobalTheory.AlgWtHW.DomLEOfSle.two_zpow_inj {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by sorry
