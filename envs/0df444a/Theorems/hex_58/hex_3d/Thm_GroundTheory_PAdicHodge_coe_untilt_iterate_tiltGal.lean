-- Prove2me | Theorems.hex_58.hex_3d.Thm_GroundTheory_PAdicHodge_coe_untilt_iterate_tiltGal
-- name    : GroundTheory.PAdicHodge.coe_untilt_iterate_tiltGal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:18:59.076526+00:00
-- url     : https://prove2.me/theorems/583d2134-1dde-5abe-875b-4e47da6507e3
-- title:
--   PAdic Hodge: coe untilt iterate tilt Gal
-- statement:
--   The PAdic Hodge construction uses the coe untilt iterate tilt Gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L149-L152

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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.coe_untilt_iterate_tiltGal (σ : Gal(PadicAlgCl p/K)) (x : 𝒪♭) (n : ℕ) :
    ((PreTilt.untilt (φi^[n] (tiltGal σ x)) : 𝒪) : ℂ_[p]) =
      σ • ((PreTilt.untilt (φi^[n] x) : 𝒪) : ℂ_[p]) := by sorry
