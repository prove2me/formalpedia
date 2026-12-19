-- Prove2me | Theorems.hex_ae.hex_c4.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_algebraMap_of_phiB_eq
-- name    : GroundTheory.PAdicHodge.ACris.exists_eq_algebraMap_of_phiB_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:14:29.537258+00:00
-- url     : https://prove2.me/theorems/aec4f3a2-01bc-5779-884b-9a1c010ca42b
-- title:
--   ACris: exists eq algebra Map of phi B eq
-- statement:
--   The ACris construction uses the exists eq algebra Map of phi B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L78-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L78-L95

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.exists_eq_algebraMap_of_phiB_eq {x : BCris hε} (hφ : phiB hε x = x)
    (hx : iotaB hε hζ x ∈ (algebraMap 𝔹 𝔹dR).range) :
    ∃ q : ℚ_[p], x = algebraMap ℚ_[p] (BCris hε) q := by sorry
