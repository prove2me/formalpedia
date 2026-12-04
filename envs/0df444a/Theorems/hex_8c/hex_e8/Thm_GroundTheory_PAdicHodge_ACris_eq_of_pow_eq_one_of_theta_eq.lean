-- Prove2me | Theorems.hex_8c.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_eq_of_pow_eq_one_of_theta_eq
-- name    : GroundTheory.PAdicHodge.ACris.eq_of_pow_eq_one_of_theta_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:51:05.642147+00:00
-- url     : https://prove2.me/theorems/8ce83ed2-ee84-5bc7-9603-aff6918b9f90
-- title:
--   ACris: eq of pow eq one of theta eq
-- statement:
--   The ACris construction uses the eq of pow eq one of theta eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisPlusInvariants.lean#L75-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisPlusInvariants.lean#L75-L91

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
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
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)

theorem GroundTheory.PAdicHodge.ACris.eq_of_pow_eq_one_of_theta_eq {u v : 𝔹} {m : ℕ} (hm : 0 < m) (hu : u ^ m = 1)
    (hv : v ^ m = 1) (hθ : thetaAlgHom p u = thetaAlgHom p v) (h0 : thetaAlgHom p v ≠ 0) :
    u = v := by sorry
