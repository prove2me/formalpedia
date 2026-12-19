-- Prove2me | Theorems.hex_a1.hex_d9.Thm_GroundTheory_PAdicHodge_WAPeriodT_toBDeRhamPlus_phiAway_muA
-- name    : GroundTheory.PAdicHodge.WAPeriodT.toBDeRhamPlus_phiAway_muA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:04:24.862095+00:00
-- url     : https://prove2.me/theorems/a1d91bfb-f018-5eed-8ee2-80a33daf2414
-- title:
--   WAPeriod T: to BDe Rham Plus phi Away mu A
-- statement:
--   The WAPeriod T construction uses the to BDe Rham Plus phi Away mu A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L286-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L286-L292

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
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
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)

theorem GroundTheory.PAdicHodge.WAPeriodT.toBDeRhamPlus_phiAway_muA (ε : 𝒪♭) :
    toBDeRhamPlus (normInteger ℂ_[p]) p (ACris.phiAway ℂ_[p] p (muA p ε)) = (1 + muBdR p ε) ^ p - 1 := by sorry
