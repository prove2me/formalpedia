-- Prove2me | Theorems.hex_c1.hex_d7.Thm_GlobalTheory_NormalBaseChange_normal_transfer
-- name    : GlobalTheory.NormalBaseChange.normal_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:16:03.800033+00:00
-- url     : https://prove2.me/theorems/c1d744de-7df6-53d3-9b2d-fdc71cf91753
-- title:
--   Normal Base Change: normal transfer
-- statement:
--   The Normal Base Change construction uses the normal transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEtaleOfIsEtaleCompletion.lean#L90-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEtaleOfIsEtaleCompletion.lean#L90-L107

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormal
import Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationTensorNormalOfCharZero
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEtaleOfIsEtaleCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.TorRef TensorProduct
open GlobalTheory GlobalTheory.NormalBaseChange

theorem GlobalTheory.NormalBaseChange.normal_transfer {S S' : Type} [CommRing S] [CommRing S'] (e : S ≃+* S')
    (h : ∀ (Q : Ideal S) [Q.IsPrime], IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (Q' : Ideal S') [Q'.IsPrime] : IsDomain (Localization.AtPrime Q') ∧ IsIntegrallyClosed (Localization.AtPrime Q') := by sorry
