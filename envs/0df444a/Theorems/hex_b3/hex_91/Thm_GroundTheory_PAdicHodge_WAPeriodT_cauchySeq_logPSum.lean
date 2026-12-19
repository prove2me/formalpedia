-- Prove2me | Theorems.hex_b3.hex_91.Thm_GroundTheory_PAdicHodge_WAPeriodT_cauchySeq_logPSum
-- name    : GroundTheory.PAdicHodge.WAPeriodT.cauchySeq_logPSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:02:30.434526+00:00
-- url     : https://prove2.me/theorems/b391bd9c-bc83-52f8-b404-908eadd98ca3
-- title:
--   WAPeriod T: cauchy Seq log PSum
-- statement:
--   The WAPeriod T construction uses the cauchy Seq log PSum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L136-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L136-L149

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

theorem GroundTheory.PAdicHodge.WAPeriodT.cauchySeq_logPSum {ρ : Set.Ioo (0 : ℝ) 1} {z : 𝔸} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ σ : Set.Ioc (0 : ℝ) ρ, (𝓣).extNorm ρ σ (awayToExt p ρ z) ≤ a) (k : ℕ) :
    CauchySeq fun N => awayToExt p ρ (logPSum p z k N) := by sorry
