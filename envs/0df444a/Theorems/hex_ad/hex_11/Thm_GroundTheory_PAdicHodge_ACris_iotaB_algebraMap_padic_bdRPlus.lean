-- Prove2me | Theorems.hex_ad.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic_bdRPlus
-- name    : GroundTheory.PAdicHodge.ACris.iotaB_algebraMap_padic_bdRPlus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:17:23.981636+00:00
-- url     : https://prove2.me/theorems/ad119e8d-c653-5eca-89cb-6556f666153a
-- title:
--   ACris: iota B algebra Map padic bd RPlus
-- statement:
--   The ACris construction uses the iota B algebra Map padic bd RPlus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenMaps.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenMaps.lean#L21-L23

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

theorem GroundTheory.PAdicHodge.ACris.iotaB_algebraMap_padic_bdRPlus (q : ℚ_[p]) :
    iotaB hε hζ (algebraMap ℚ_[p] (BCris hε) q) = algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 q) := by sorry
