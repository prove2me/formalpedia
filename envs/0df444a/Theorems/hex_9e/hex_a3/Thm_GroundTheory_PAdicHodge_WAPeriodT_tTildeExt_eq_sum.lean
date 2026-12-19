-- Prove2me | Theorems.hex_9e.hex_a3.Thm_GroundTheory_PAdicHodge_WAPeriodT_tTildeExt_eq_sum
-- name    : GroundTheory.PAdicHodge.WAPeriodT.tTildeExt_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:02:46.275324+00:00
-- url     : https://prove2.me/theorems/9ea35d1a-acb1-59bb-b731-0b4690e0ad4f
-- title:
--   WAPeriod T: t Tilde Ext eq sum
-- statement:
--   The WAPeriod T construction uses the t Tilde Ext eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L324-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAPeriodT.lean#L324-L327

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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ

theorem GroundTheory.PAdicHodge.WAPeriodT.tTildeExt_eq_sum (ρ : Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    tTildeExt p ε ρ = awayToExt p ρ (∑ i ∈ Finset.range m, logCoeff p (i + 1) * muA p ε ^ (i + 1)) +
      awayToExt p ρ (muA p ε) ^ (m + 1) * logTail p ρ (muA p ε) (m + 1) := by sorry
