-- Prove2me | Theorems.hex_5f.hex_a2.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToAway_algebraMap
-- name    : GroundTheory.PAdicHodge.WittTilt.wittFpbarToAway_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:01:37.016505+00:00
-- url     : https://prove2.me/theorems/5fa2e4b9-4939-5158-ba7d-5dffd67f42e0
-- title:
--   Witt Tilt: witt Fpbar To Away algebra Map
-- statement:
--   The Witt Tilt construction uses the witt Fpbar To Away algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L91-L93

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector PhiGamma EigenWitt ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)

theorem GroundTheory.PAdicHodge.WittTilt.wittFpbarToAway_algebraMap (w : W̄) :
    wittFpbarToAway p (algebraMap W̄ (WFrac p) w) = algebraMap (AInf ℂ_[p] p) 𝔸 (wittToAInf w) := by sorry
