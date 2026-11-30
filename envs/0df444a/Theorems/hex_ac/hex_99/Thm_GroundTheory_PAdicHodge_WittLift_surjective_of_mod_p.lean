-- Prove2me | Theorems.hex_ac.hex_99.Thm_GroundTheory_PAdicHodge_WittLift_surjective_of_mod_p
-- name    : GroundTheory.PAdicHodge.WittLift.surjective_of_mod_p
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:56.433819+00:00
-- url     : https://prove2.me/theorems/ac9920cd-afab-442c-8f1a-ba79365adb1d
-- title:
--   Witt Lift: surjective of mod p
-- statement:
--   The Witt Lift construction uses the surjective of mod p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L50-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L50-L93

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] [PerfectRing k p]

theorem GroundTheory.PAdicHodge.WittLift.surjective_of_mod_p {ι : Type*} (T : (ι → 𝕎 k) →+ (ι → 𝕎 k))
    (hT : ∀ x, T ((p : 𝕎 k) • x) = (p : 𝕎 k) • T x)
    (hmod : ∀ z, ∃ x y, z = T x + (p : 𝕎 k) • y) : Function.Surjective T := by sorry
