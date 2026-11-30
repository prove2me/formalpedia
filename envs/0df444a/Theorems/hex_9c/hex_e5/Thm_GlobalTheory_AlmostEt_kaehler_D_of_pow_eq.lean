-- Prove2me | Theorems.hex_9c.hex_e5.Thm_GlobalTheory_AlmostEt_kaehler_D_of_pow_eq
-- name    : GlobalTheory.AlmostEt.kaehler_D_of_pow_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:58.834827+00:00
-- url     : https://prove2.me/theorems/9ce52d10-2015-5bfe-b473-a8e7edf67fda
-- title:
--   Almost Et: kaehler D of pow eq
-- statement:
--   The Almost Et construction uses the kaehler D of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KaehlerDOfPowEq.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KaehlerDOfPowEq.lean#L8-L19

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDOfPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.kaehler_D_of_pow_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (a b : S) (m : ℕ) (h : a ^ m = b) :
    a • KaehlerDifferential.D R S b = ((m : S) * b) • KaehlerDifferential.D R S a := by sorry
