-- Prove2me | Theorems.hex_d8.hex_34.Thm_GroundTheory_PAdicHodge_WAFrac_resCirc_toAnn
-- name    : GroundTheory.PAdicHodge.WAFrac.resCirc_toAnn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:08:48.16708+00:00
-- url     : https://prove2.me/theorems/d834a323-ef2e-500a-87a4-2d5651b417d7
-- title:
--   WAFrac: res Circ to Ann
-- statement:
--   The WAFrac construction uses the res Circ to Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L96-L99

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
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

theorem GroundTheory.PAdicHodge.WAFrac.resCirc_toAnn (w : (𝓣).RobbaExt ρ1) :
    resCirc p ρ1 ((𝓣).toAnn ρ1 (inRad p ρ1) w) =
      (𝓣).toAnn (circ p ρ1) (topRad (circ p ρ1)) ((𝓣).res ((𝔽).powRadius_le_self ρ1) w) := by sorry
