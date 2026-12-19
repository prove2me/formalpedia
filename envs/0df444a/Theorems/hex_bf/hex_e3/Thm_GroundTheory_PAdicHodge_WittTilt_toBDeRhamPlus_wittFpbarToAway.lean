-- Prove2me | Theorems.hex_bf.hex_e3.Thm_GroundTheory_PAdicHodge_WittTilt_toBDeRhamPlus_wittFpbarToAway
-- name    : GroundTheory.PAdicHodge.WittTilt.toBDeRhamPlus_wittFpbarToAway
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:01:16.772967+00:00
-- url     : https://prove2.me/theorems/bfe38e42-037b-5fc3-9f01-5c295bc1274a
-- title:
--   Witt Tilt: to BDe Rham Plus witt Fpbar To Away
-- statement:
--   The Witt Tilt construction uses the to BDe Rham Plus witt Fpbar To Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L103-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L103-L112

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

theorem GroundTheory.PAdicHodge.WittTilt.toBDeRhamPlus_wittFpbarToAway (x : WFrac p) :
    toBDeRhamPlus (normInteger ℂ_[p]) p (wittFpbarToAway p x) =
      iotaPlus ℂ_[p] p (wittFpbarToBCrisPlus p x) := by sorry
