-- Prove2me | Theorems.hex_64.hex_3a.Thm_GroundTheory_PAdicHodge_tiltGal_mul
-- name    : GroundTheory.PAdicHodge.tiltGal_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:50:25.418866+00:00
-- url     : https://prove2.me/theorems/643a0c8a-1920-5da7-ad6e-a6b3fd9466c8
-- title:
--   PAdic Hodge: tilt Gal mul
-- statement:
--   The PAdic Hodge construction uses the tilt Gal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L154-L157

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

theorem GroundTheory.PAdicHodge.tiltGal_mul (σ τ : Gal(PadicAlgCl p/K)) (x : 𝒪♭) :
    tiltGal (σ * τ) x = tiltGal σ (tiltGal τ x) := by sorry
