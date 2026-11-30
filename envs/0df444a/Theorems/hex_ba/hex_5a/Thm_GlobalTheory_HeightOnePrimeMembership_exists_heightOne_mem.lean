-- Prove2me | Theorems.hex_ba.hex_5a.Thm_GlobalTheory_HeightOnePrimeMembership_exists_heightOne_mem
-- name    : GlobalTheory.HeightOnePrimeMembership.exists_heightOne_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:59:33.282772+00:00
-- url     : https://prove2.me/theorems/ba5a636f-0ae2-41b0-92b6-a49741e900fe
-- title:
--   Height One Prime Membership: exists height One mem
-- statement:
--   The Height One Prime Membership construction uses the exists height One mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHeightOneMem.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHeightOneMem.lean#L7-L26

import Mathlib
import Definitions.hex_51.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeightOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeightOnePrimeMembership
open NumberField

theorem GlobalTheory.HeightOnePrimeMembership.exists_heightOne_mem (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : Nat.Prime p) :
    ∃ w : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers E),
      (p : RingOfIntegers E) ∈ w.asIdeal := by sorry
