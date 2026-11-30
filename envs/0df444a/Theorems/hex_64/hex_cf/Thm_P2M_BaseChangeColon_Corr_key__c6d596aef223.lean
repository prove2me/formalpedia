-- Prove2me | Theorems.hex_64.hex_cf.Thm_P2M_BaseChangeColon_Corr_key__c6d596aef223
-- name    : P2M_BaseChangeColon_Corr_key__c6d596aef223
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:22:17.639059+00:00
-- url     : https://prove2.me/theorems/64cfe0e7-e3ba-4f64-becb-723f9ba426b9
-- title:
--   P2 M Base Change Colon Corr key  c6d596aef223: P2 M Base Change Colon Corr key  c6d596aef223
-- statement:
--   The P2 M Base Change Colon Corr key  c6d596aef223 construction uses the P2 M Base Change Colon Corr key  c6d596aef223 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/LengthLocQuot.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/LengthLocQuot.lean#L58-L65

import Mathlib
import Definitions.hex_df.hex_f1.Def_Development_WeilBound_CoreStatements_IdealCycleValues_LengthLocQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.Corr
variable {R R' : Type*} [CommRing R] [CommRing R'] {φ : R →+* R'} {P' : Ideal R'} {s : R}

theorem P2M_BaseChangeColon_Corr_key__c6d596aef223 (h : ∀ r : R', ∃ (n : ℕ) (g : R), φ s ^ n * r - φ g ∈ P') (J : Ideal R) (hJ : P'.comap φ ≤ J)
    {t : R} (ht : φ t ∈ P' ⊔ J.map φ) : ∃ n : ℕ, s ^ n * t ∈ J := by sorry

alias «BaseChangeColon».«Corr».«key'» := P2M_BaseChangeColon_Corr_key__c6d596aef223
