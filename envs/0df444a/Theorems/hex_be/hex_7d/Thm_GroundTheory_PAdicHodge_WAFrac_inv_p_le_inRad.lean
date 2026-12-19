-- Prove2me | Theorems.hex_be.hex_7d.Thm_GroundTheory_PAdicHodge_WAFrac_inv_p_le_inRad
-- name    : GroundTheory.PAdicHodge.WAFrac.inv_p_le_inRad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:17:56.397042+00:00
-- url     : https://prove2.me/theorems/be7db510-d297-522d-8767-30815e1497a0
-- title:
--   WAFrac: inv p le in Rad
-- statement:
--   The WAFrac construction uses the inv p le in Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracMain.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracMain.lean#L60-L61

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p

theorem GroundTheory.PAdicHodge.WAFrac.inv_p_le_inRad : (p : ℝ)⁻¹ ≤ ((inRad p (radRho (p := p)) : Set.Ioc (0 : ℝ) _) : ℝ) := by sorry
