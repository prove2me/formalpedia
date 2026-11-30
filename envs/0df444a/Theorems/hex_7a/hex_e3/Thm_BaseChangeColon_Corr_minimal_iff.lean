-- Prove2me | Theorems.hex_7a.hex_e3.Thm_BaseChangeColon_Corr_minimal_iff
-- name    : BaseChangeColon.Corr.minimal_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:23:07.018186+00:00
-- url     : https://prove2.me/theorems/7ae38706-b631-4359-b9a1-87faabf7173c
-- title:
--   Corr: minimal iff
-- statement:
--   The Corr construction uses the minimal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/LengthLocQuot.lean#L95-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/LengthLocQuot.lean#L95-L111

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

theorem BaseChangeColon.Corr.minimal_iff (h : ∀ r : R', ∃ (n : ℕ) (g : R), φ s ^ n * r - φ g ∈ P') (J : Ideal R)
    (hJ : P'.comap φ ≤ J) {W' : Ideal R'} (hW' : W'.IsPrime) (hPW : P' ≤ W') (hs : φ s ∉ W') :
    W' ∈ (P' ⊔ J.map φ).minimalPrimes ↔ W'.comap φ ∈ J.minimalPrimes := by sorry
