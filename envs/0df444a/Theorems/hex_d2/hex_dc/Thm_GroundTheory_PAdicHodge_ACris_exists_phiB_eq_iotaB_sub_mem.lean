-- Prove2me | Theorems.hex_d2.hex_dc.Thm_GroundTheory_PAdicHodge_ACris_exists_phiB_eq_iotaB_sub_mem
-- name    : GroundTheory.PAdicHodge.ACris.exists_phiB_eq_iotaB_sub_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:13:56.346488+00:00
-- url     : https://prove2.me/theorems/d2dc9879-9fac-50f4-9547-91954ecab945
-- title:
--   ACris: exists phi B eq iota B sub mem
-- statement:
--   The ACris construction uses the exists phi B eq iota B sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L136-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L136-L148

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
set_option maxHeartbeats 12000000

theorem GroundTheory.PAdicHodge.ACris.exists_phiB_eq_iotaB_sub_mem (z : 𝔹dR) :
    ∃ x : BCris hε, phiB hε x = x ∧ iotaB hε hζ x - z ∈ (algebraMap 𝔹 𝔹dR).range := by sorry
