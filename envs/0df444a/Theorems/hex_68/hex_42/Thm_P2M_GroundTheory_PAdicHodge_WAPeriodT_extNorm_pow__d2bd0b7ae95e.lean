-- Prove2me | Theorems.hex_68.hex_42.Thm_P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_pow__d2bd0b7ae95e
-- name    : P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_pow__d2bd0b7ae95e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:08:57.058248+00:00
-- url     : https://prove2.me/theorems/6842f9aa-3dcc-5c46-9f41-017561ca7721
-- title:
--   P2 M Ground Theory PAdic Hodge WAPeriod T ext Norm pow  d2bd0b7ae95e: P2 M Ground Theory PAdic Hodge WAPeriod T ext Norm pow  d2bd0b7ae95e
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAPeriod T ext Norm pow  d2bd0b7ae95e construction uses the P2 M Ground Theory PAdic Hodge WAPeriod T ext Norm pow  d2bd0b7ae95e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L24-L28

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_52.hex_ec.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82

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

theorem P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_pow__d2bd0b7ae95e {ρ : Set.Ioo (0 : ℝ) 1} (σ : Set.Ioc (0 : ℝ) ρ) (x : (𝓣).RobbaExt ρ) (n : ℕ) :
    (𝓣).extNorm ρ σ (x ^ n) = (𝓣).extNorm ρ σ x ^ n := by sorry

alias «GroundTheory».«PAdicHodge».«WAPeriodT».«extNorm_pow'» := P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_pow__d2bd0b7ae95e
