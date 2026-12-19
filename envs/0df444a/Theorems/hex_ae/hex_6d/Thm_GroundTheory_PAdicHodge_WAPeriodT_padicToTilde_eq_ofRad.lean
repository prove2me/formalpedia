-- Prove2me | Theorems.hex_ae.hex_6d.Thm_GroundTheory_PAdicHodge_WAPeriodT_padicToTilde_eq_ofRad
-- name    : GroundTheory.PAdicHodge.WAPeriodT.padicToTilde_eq_ofRad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:02:50.833534+00:00
-- url     : https://prove2.me/theorems/ae6de4c0-2fbf-5f4b-8dee-b65eea26afa6
-- title:
--   WAPeriod T: padic To Tilde eq of Rad
-- statement:
--   The WAPeriod T construction uses the padic To Tilde eq of Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L294-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L294-L299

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

theorem GroundTheory.PAdicHodge.WAPeriodT.padicToTilde_eq_ofRad (q : ℚ_[p]) (ρ : Set.Ioo (0 : ℝ) 1) :
    padicToTilde p q = (𝓣).ofRad ρ (awayToExt p ρ (wittFpbarToAway p (padicToWFrac p q))) := by sorry
