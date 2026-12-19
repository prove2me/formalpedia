-- Prove2me | Theorems.hex_61.hex_7c.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_frobCirc_sub_eq_zero
-- name    : GroundTheory.PAdicHodge.WAFrac.annNorm_frobCirc_sub_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:09:11.249198+00:00
-- url     : https://prove2.me/theorems/617cd73b-b50e-5d81-b8b7-b31a20501fc2
-- title:
--   WAFrac: ann Norm frob Circ sub eq zero
-- statement:
--   The WAFrac construction uses the ann Norm frob Circ sub eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L230-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L230-L268

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable (p) (ρ1 : Set.Ioo (0 : ℝ) 1)
variable {p}
variable (hσ : (p : ℝ)⁻¹ ≤ ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ))
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 1600000
include hε hζ

theorem GroundTheory.PAdicHodge.WAFrac.annNorm_frobCirc_sub_eq_zero {a b : BCrisPlus ℂ_[p] p} (hb : b ≠ 0)
    (hφ : phiPlus ℂ_[p] p a * b = (p : BCrisPlus ℂ_[p] p) * a * phiPlus ℂ_[p] p b) {m : ℕ}
    {Y : (𝓣).Ann ρ1 (inRad p ρ1)}
    (hY : Y * bcrisToAnn hσ b = (𝓣).toAnn ρ1 (inRad p ρ1) (tTildeExt p ε ρ1) ^ m * bcrisToAnn hσ a) :
    (𝓣).annNorm (circ p ρ1) (topRad (circ p ρ1)) (circRad p ρ1)
      (frobCirc p ρ1 Y - (p : (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1))) ^ (m + 1) * resCirc p ρ1 Y) = 0 := by sorry
