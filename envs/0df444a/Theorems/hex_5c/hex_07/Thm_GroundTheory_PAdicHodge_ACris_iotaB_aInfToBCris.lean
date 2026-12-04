-- Prove2me | Theorems.hex_5c.hex_07.Thm_GroundTheory_PAdicHodge_ACris_iotaB_aInfToBCris
-- name    : GroundTheory.PAdicHodge.ACris.iotaB_aInfToBCris
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:17:29.293012+00:00
-- url     : https://prove2.me/theorems/5c07dc98-2e9f-5848-a8f1-c89593547aef
-- title:
--   ACris: iota B a Inf To BCris
-- statement:
--   The ACris construction uses the iota B a Inf To BCris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenMaps.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenMaps.lean#L31-L34

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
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
include hζ
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.ACris.iotaB_aInfToBCris (w : AInf ℂ_[p] p) :
    iotaB hε hζ (aInfToBCris hε w) =
      algebraMap 𝔹 𝔹dR (wittToBDeRhamPlus (normInteger ℂ_[p]) p w) := by sorry
