-- Prove2me | Theorems.hex_4c.hex_69.Thm_P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_awayToExt_algebraMap_le__56a1b1ad86fe
-- name    : P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_awayToExt_algebraMap_le__56a1b1ad86fe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:02:51.643746+00:00
-- url     : https://prove2.me/theorems/4c69492e-39d4-52aa-9539-1c3603be8d99
-- title:
--   P2 M Ground Theory PAdic Hodge WAPeriod T ext Norm away To Ext algebra Map le  56a1b1ad86fe: P2 M Ground Theory PAdic Hodge WAPeriod T ext Norm away To Ext algebra Map le  56a1b1ad86fe
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAPeriod T ext Norm away To Ext algebra Map le  56a1b1ad86fe construction uses the P2 M Ground Theory PAdic Hodge WAPeriod T ext Norm away To Ext algebra Map le  56a1b1ad86fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L30-L35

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

theorem P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_awayToExt_algebraMap_le__56a1b1ad86fe (ρ : Set.Ioo (0 : ℝ) 1) (σ : Set.Ioc (0 : ℝ) ρ)
    (y : AInf ℂ_[p] p) : (𝓣).extNorm ρ σ (awayToExt p ρ (algebraMap _ 𝔸 y)) ≤ 1 := by sorry

alias «GroundTheory».«PAdicHodge».«WAPeriodT».«extNorm_awayToExt_algebraMap_le'» := P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_awayToExt_algebraMap_le__56a1b1ad86fe
