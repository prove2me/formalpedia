-- Prove2me | Theorems.hex_54.hex_ce.Thm_GroundTheory_PAdicHodge_epsPow_add
-- name    : GroundTheory.PAdicHodge.epsPow_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:42.556059+00:00
-- url     : https://prove2.me/theorems/54cefd1e-46f7-5cc6-a00a-253e9afdfcd0
-- title:
--   PAdic Hodge: eps Pow add
-- statement:
--   The PAdic Hodge construction uses the eps Pow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerEps.lean#L82-L88

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime

theorem GroundTheory.PAdicHodge.epsPow_add {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (a b : ℤ_[p]) :
    epsPow hε (a + b) = epsPow hε a * epsPow hε b := by sorry
