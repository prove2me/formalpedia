-- Prove2me | Theorems.hex_d0.hex_0d.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_bcrisToAnn_pos
-- name    : GroundTheory.PAdicHodge.WAFrac.annNorm_bcrisToAnn_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:18.234154+00:00
-- url     : https://prove2.me/theorems/d00d065f-6892-5e2a-b1ee-3476c9a7e145
-- title:
--   WAFrac: ann Norm bcris To Ann pos
-- statement:
--   The WAFrac construction uses the ann Norm bcris To Ann pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L212-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L212-L227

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

theorem GroundTheory.PAdicHodge.WAFrac.annNorm_bcrisToAnn_pos {b : BCrisPlus ℂ_[p] p} (hb : b ≠ 0) (r : AnnRad ρ0 σ0) :
    0 < (𝓣).annNorm ρ0 σ0 r (bcrisToAnn hσ b) := by sorry
