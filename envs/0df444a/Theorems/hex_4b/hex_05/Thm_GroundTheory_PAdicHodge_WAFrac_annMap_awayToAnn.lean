-- Prove2me | Theorems.hex_4b.hex_05.Thm_GroundTheory_PAdicHodge_WAFrac_annMap_awayToAnn
-- name    : GroundTheory.PAdicHodge.WAFrac.annMap_awayToAnn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:18.365478+00:00
-- url     : https://prove2.me/theorems/4b059bd7-89d1-5b3d-922d-2c60966e5482
-- title:
--   WAFrac: ann Map away To Ann
-- statement:
--   The WAFrac construction uses the ann Map away To Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L52-L56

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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (hσ : (p : ℝ)⁻¹ ≤ σ0)

theorem GroundTheory.PAdicHodge.WAFrac.annMap_awayToAnn (σ : Gal(PadicAlgCl p/K)) (z : 𝔸) :
    (galIso σ).annMap (awayToAnn ρ0 σ0 z) = awayToAnn ρ0 σ0 (ACris.galAway σ z) := by sorry
