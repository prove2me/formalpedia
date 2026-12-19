-- Prove2me | Theorems.hex_5b.hex_5a.Thm_GroundTheory_PAdicHodge_WAFrac_ptEval_tTilde_eq_zero_of_dvd
-- name    : GroundTheory.PAdicHodge.WAFrac.ptEval_tTilde_eq_zero_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:08:54.109785+00:00
-- url     : https://prove2.me/theorems/5b5ad1a4-4ace-535b-962f-2b72dfccaee5
-- title:
--   WAFrac: pt Eval t Tilde eq zero of dvd
-- statement:
--   The WAFrac construction uses the pt Eval t Tilde eq zero of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracLemmaO.lean#L162-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracLemmaO.lean#L162-L187

import Mathlib
import Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WAFrac.ptEval_tTilde_eq_zero_of_dvd {ξ' : (𝓣).int} (hξ' : (𝓣).IsPrimOne ξ')
    (hr0 : (p : ℝ)⁻¹ ≤ (𝓣).ptRad ξ') (hr1 : (𝓣).ptRad ξ' ≤ radTwo p)
    {b δ : BCrisPlus ℂ_[p] p} {M : ℕ} (hδ : b * δ = periodTPlus hε ^ M)
    (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (𝓣).ptRad ξ' < ρ) {zρ : (𝓣).RobbaExt ρ}
    (hbz : ∀ (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0) (hσ : (p : ℝ)⁻¹ ≤ σ0),
      (ρ0 : ℝ) ≤ radTwo p → ∀ (hρ' : (ρ0 : ℝ) ≤ ρ), bcrisToAnn hσ b = (𝓣).toAnn ρ0 σ0 ((𝓣).res hρ' zρ))
    (hzvan : (𝓣).ptEval hξ' hρ.le zρ = 0) (w : (𝓣).RobbaExt ρ) (hw : (𝓣).ofRad ρ w = tTilde p ε) :
    (𝓣).ptEval hξ' hρ.le w = 0 := by sorry
