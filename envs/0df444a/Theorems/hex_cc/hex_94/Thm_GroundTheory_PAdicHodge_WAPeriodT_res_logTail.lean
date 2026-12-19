-- Prove2me | Theorems.hex_cc.hex_94.Thm_GroundTheory_PAdicHodge_WAPeriodT_res_logTail
-- name    : GroundTheory.PAdicHodge.WAPeriodT.res_logTail
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:02:49.770347+00:00
-- url     : https://prove2.me/theorems/cc944620-154c-5d62-88ae-c781a985f1d5
-- title:
--   WAPeriod T: res log Tail
-- statement:
--   The WAPeriod T construction uses the res log Tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L174-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L174-L181

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res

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

theorem GroundTheory.PAdicHodge.WAPeriodT.res_logTail {ρ0 ρ1 : Set.Ioo (0 : ℝ) 1} {z : 𝔸} (h : (ρ1 : ℝ) ≤ ρ0) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ σ : Set.Ioc (0 : ℝ) ρ0, (𝓣).extNorm ρ0 σ (awayToExt p ρ0 z) ≤ a)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hz' : ∀ σ : Set.Ioc (0 : ℝ) ρ1, (𝓣).extNorm ρ1 σ (awayToExt p ρ1 z) ≤ b) (k : ℕ) :
    (𝓣).res h (logTail p ρ0 z k) = logTail p ρ1 z k := by sorry
