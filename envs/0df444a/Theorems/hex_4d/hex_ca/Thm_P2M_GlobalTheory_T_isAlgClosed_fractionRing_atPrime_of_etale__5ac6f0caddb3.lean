-- Prove2me | Theorems.hex_4d.hex_ca.Thm_P2M_GlobalTheory_T_isAlgClosed_fractionRing_atPrime_of_etale__5ac6f0caddb3
-- name    : P2M_GlobalTheory_T_isAlgClosed_fractionRing_atPrime_of_etale__5ac6f0caddb3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:12.245657+00:00
-- url     : https://prove2.me/theorems/4dca9a6e-77b8-593c-b652-6b1eab37383b
-- title:
--   P2 M Global Theory T is Alg Closed fraction Ring at Prime of etale  5ac6f0caddb3: P2 M Global Theory T is Alg Closed fraction Ring at Prime of etale  5ac6f0caddb3
-- statement:
--   The P2 M Global Theory T is Alg Closed fraction Ring at Prime of etale  5ac6f0caddb3 construction uses the P2 M Global Theory T is Alg Closed fraction Ring at Prime of etale  5ac6f0caddb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRingAtPrimeOfEtaleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRingAtPrimeOfEtaleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingAtPrimeOfEtale
import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingAtPrimeOfEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isAlgClosed_fractionRing_atPrime_of_etale__5ac6f0caddb3 : ∀ (T E : Type) [CommRing T] [IsDomain T] [CommRing E] [Algebra T E] [Algebra.Etale T E] (P : Ideal E) [P.IsPrime] [IsDomain (Localization.AtPrime P)], IsAlgClosed (FractionRing T) → IsAlgClosed (FractionRing (Localization.AtPrime P)) := by sorry

alias «GlobalTheory».«T».«isAlgClosed_fractionRing_atPrime_of_etale'» := P2M_GlobalTheory_T_isAlgClosed_fractionRing_atPrime_of_etale__5ac6f0caddb3
