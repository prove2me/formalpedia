-- Prove2me | Theorems.hex_69.hex_63.Thm_GroundTheory_PAdicHodge_WAFrac_annRes_annFrob_acrisToAnn
-- name    : GroundTheory.PAdicHodge.WAFrac.annRes_annFrob_acrisToAnn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:07:15.170273+00:00
-- url     : https://prove2.me/theorems/69633579-0e2b-5ba4-9b30-2528014911ba
-- title:
--   WAFrac: ann Res ann Frob acris To Ann
-- statement:
--   The WAFrac construction uses the ann Res ann Frob acris To Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L148-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L148-L163

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1}
  (h : (ρ1 : ℝ) ≤ (frob ℂ_[p] p).powRadius ρ0) (hs : (((frob ℂ_[p] p).powRad σ0 :
    Set.Ioc (0 : ℝ) ((frob ℂ_[p] p).powRadius ρ0)) : ℝ) ≤ σ1)
  (hσ : (p : ℝ)⁻¹ ≤ σ0) (hσ1 : (p : ℝ)⁻¹ ≤ σ1)
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WAFrac.annRes_annFrob_acrisToAnn (a : ACris ℂ_[p] p) :
    (𝓣).annRes h hs ((frob ℂ_[p] p).annFrob (acrisToAnn hσ a)) = acrisToAnn hσ1 (phi ℂ_[p] p a) := by sorry
