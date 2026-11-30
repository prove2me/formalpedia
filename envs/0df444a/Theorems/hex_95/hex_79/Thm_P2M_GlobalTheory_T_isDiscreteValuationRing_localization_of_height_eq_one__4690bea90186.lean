-- Prove2me | Theorems.hex_95.hex_79.Thm_P2M_GlobalTheory_T_isDiscreteValuationRing_localization_of_height_eq_one__4690bea90186
-- name    : P2M_GlobalTheory_T_isDiscreteValuationRing_localization_of_height_eq_one__4690bea90186
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:56:15.610761+00:00
-- url     : https://prove2.me/theorems/95792974-0a2f-4e89-b3a9-2c4fc7bc86ad
-- title:
--   P2 M Global Theory T is Discrete Valuation Ring localization of height eq one  4690bea90186: P2 M Global Theory T is Discrete Valuation Ring localization of height eq one  4690bea90186
-- statement:
--   The P2 M Global Theory T is Discrete Valuation Ring localization of height eq one  4690bea90186 construction uses the P2 M Global Theory T is Discrete Valuation Ring localization of height eq one  4690bea90186 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalizationAtPrimeIsDiscreteValuationRingOfHeigStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalizationAtPrimeIsDiscreteValuationRingOfHeigStatement.lean#L5-L6

import Mathlib
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeig
import Mathlib
import Definitions.hex_8a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeigStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isDiscreteValuationRing_localization_of_height_eq_one__4690bea90186 : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] (q : Ideal A) [q.IsPrime], q.height = 1 → IsDiscreteValuationRing (Localization.AtPrime q) := by sorry

alias «GlobalTheory».«T».«isDiscreteValuationRing_localization_of_height_eq_one'» := P2M_GlobalTheory_T_isDiscreteValuationRing_localization_of_height_eq_one__4690bea90186
