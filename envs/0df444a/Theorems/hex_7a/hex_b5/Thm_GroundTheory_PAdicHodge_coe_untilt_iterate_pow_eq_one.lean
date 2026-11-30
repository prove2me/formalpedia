-- Prove2me | Theorems.hex_7a.hex_b5.Thm_GroundTheory_PAdicHodge_coe_untilt_iterate_pow_eq_one
-- name    : GroundTheory.PAdicHodge.coe_untilt_iterate_pow_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:48.183847+00:00
-- url     : https://prove2.me/theorems/7ab548af-254d-5f1a-885c-eea24289ceb7
-- title:
--   PAdic Hodge: coe untilt iterate pow eq one
-- statement:
--   The PAdic Hodge construction uses the coe untilt iterate pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L53-L55

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime

theorem GroundTheory.PAdicHodge.coe_untilt_iterate_pow_eq_one {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (n : ℕ) :
    ((PreTilt.untilt (φi^[n] ε) : 𝒪) : ℂ_[p]) ^ p ^ n = 1 := by sorry
