-- Prove2me | Theorems.hex_cf.hex_ce.Thm_GroundTheory_PAdicHodge_WAFrac_radInvP_le
-- name    : GroundTheory.PAdicHodge.WAFrac.radInvP_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:07:36.916104+00:00
-- url     : https://prove2.me/theorems/cfcea18f-015b-534f-afd5-08d5ea6acbf8
-- title:
--   WAFrac: rad Inv P le
-- statement:
--   The WAFrac construction uses the rad Inv P le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L175-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L175-L175

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable (hσ : (p : ℝ)⁻¹ ≤ σ0)

theorem GroundTheory.PAdicHodge.WAFrac.radInvP_le : ((radInvP hσ : Set.Ioc (0 : ℝ) ρ0) : ℝ) ≤ σ0 := by sorry
