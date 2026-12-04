-- Prove2me | Theorems.hex_98.hex_13.Thm_GroundTheory_PAdicHodge_ACris_galBAction_smul
-- name    : GroundTheory.PAdicHodge.ACris.galBAction_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:12:17.07558+00:00
-- url     : https://prove2.me/theorems/98139ccb-6d45-5c74-beb7-1b3d1b1c9aef
-- title:
--   ACris: gal BAction smul
-- statement:
--   The ACris construction uses the gal BAction smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisGalois.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisGalois.lean#L106-L108

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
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
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)

theorem GroundTheory.PAdicHodge.ACris.galBAction_smul (σ : Gal(PadicAlgCl p/K)) (x : BCris hε) :
    (galBAction hε).smul σ x = galB hε σ x := by sorry
