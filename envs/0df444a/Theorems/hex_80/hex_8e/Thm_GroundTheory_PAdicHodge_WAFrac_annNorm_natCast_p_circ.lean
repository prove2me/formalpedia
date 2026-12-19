-- Prove2me | Theorems.hex_80.hex_8e.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_natCast_p_circ
-- name    : GroundTheory.PAdicHodge.WAFrac.annNorm_natCast_p_circ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:08:47.891336+00:00
-- url     : https://prove2.me/theorems/808e768d-c7bd-5252-8aad-7213099a8c89
-- title:
--   WAFrac: ann Norm nat Cast p circ
-- statement:
--   The WAFrac construction uses the ann Norm nat Cast p circ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L101-L103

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

theorem GroundTheory.PAdicHodge.WAFrac.annNorm_natCast_p_circ :
    (𝓣).annNorm _ _ (circRad p ρ1) (p : (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1))) = (ρ1 : ℝ) ^ p := by sorry
