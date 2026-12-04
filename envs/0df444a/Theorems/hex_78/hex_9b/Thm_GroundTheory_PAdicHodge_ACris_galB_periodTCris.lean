-- Prove2me | Theorems.hex_78.hex_9b.Thm_GroundTheory_PAdicHodge_ACris_galB_periodTCris
-- name    : GroundTheory.PAdicHodge.ACris.galB_periodTCris
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:34:51.876984+00:00
-- url     : https://prove2.me/theorems/789b12d0-0d57-5539-9e1a-e97c771e6686
-- title:
--   ACris: gal B period TCris
-- statement:
--   The ACris construction uses the gal B period TCris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerBCris.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerBCris.lean#L35-L43

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.galB_periodTCris {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) (σ : Gal(PadicAlgCl p/K)) :
    galB hε σ (periodTCris hε) =
      algebraMap ℚ_[p] (BCris hε) ((cycloChar K σ : ℤ_[p]) : ℚ_[p]) * periodTCris hε := by sorry
