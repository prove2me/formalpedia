-- Prove2me | Theorems.hex_b8.hex_c8.Thm_GroundTheory_PAdicHodge_kummerCocycle_eq_of_tiltGal_eq
-- name    : GroundTheory.PAdicHodge.kummerCocycle_eq_of_tiltGal_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:49:38.227799+00:00
-- url     : https://prove2.me/theorems/b8c878d4-bb31-542e-bfce-f4606468cb5e
-- title:
--   PAdic Hodge: kummer Cocycle eq of tilt Gal eq
-- statement:
--   The PAdic Hodge construction uses the kummer Cocycle eq of tilt Gal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L214-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L214-L218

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

theorem GroundTheory.PAdicHodge.kummerCocycle_eq_of_tiltGal_eq {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt (φi ε) ≠ 1) {x : 𝒪♭} (hx : x ≠ 0)
    (hfix : ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt x : 𝒪) : ℂ_[p]) = ((PreTilt.untilt x : 𝒪) : ℂ_[p])) {σ : Gal(PadicAlgCl p/K)} {a : ℤ_[p]}
    (h : tiltGal σ x = x * epsPow hε a) : kummerCocycle hε hζ hx hfix σ = a := by sorry
