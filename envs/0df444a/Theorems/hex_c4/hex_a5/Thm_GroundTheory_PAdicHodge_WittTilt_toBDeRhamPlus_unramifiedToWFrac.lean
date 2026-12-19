-- Prove2me | Theorems.hex_c4.hex_a5.Thm_GroundTheory_PAdicHodge_WittTilt_toBDeRhamPlus_unramifiedToWFrac
-- name    : GroundTheory.PAdicHodge.WittTilt.toBDeRhamPlus_unramifiedToWFrac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:01:37.299621+00:00
-- url     : https://prove2.me/theorems/c4a56cfe-c4dd-5391-871a-0ed5b28532c4
-- title:
--   Witt Tilt: to BDe Rham Plus unramified To WFrac
-- statement:
--   The Witt Tilt construction uses the to BDe Rham Plus unramified To WFrac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L222-L226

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

theorem GroundTheory.PAdicHodge.WittTilt.toBDeRhamPlus_unramifiedToWFrac (u : unramifiedClosure p) :
    toBDeRhamPlus (normInteger ℂ_[p]) p (wittFpbarToAway p (unramifiedToWFrac p u)) =
      algClToBdR p u := by sorry
