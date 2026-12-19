-- Prove2me | Theorems.hex_c7.hex_0d.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToBCrisPlus_frobFrac
-- name    : GroundTheory.PAdicHodge.WittTilt.wittFpbarToBCrisPlus_frobFrac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:01:29.282704+00:00
-- url     : https://prove2.me/theorems/c70d944c-2ffe-5280-aa27-f5dbf102615c
-- title:
--   Witt Tilt: witt Fpbar To BCris Plus frob Frac
-- statement:
--   The Witt Tilt construction uses the witt Fpbar To BCris Plus frob Frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommonKappa.lean#L56-L66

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
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WittTilt.wittFpbarToBCrisPlus_frobFrac (x : WFrac p) :
    wittFpbarToBCrisPlus p (frobFrac p x) = phiPlus ℂ_[p] p (wittFpbarToBCrisPlus p x) := by sorry
