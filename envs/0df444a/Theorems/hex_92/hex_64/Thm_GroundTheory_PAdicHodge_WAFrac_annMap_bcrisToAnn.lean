-- Prove2me | Theorems.hex_92.hex_64.Thm_GroundTheory_PAdicHodge_WAFrac_annMap_bcrisToAnn
-- name    : GroundTheory.PAdicHodge.WAFrac.annMap_bcrisToAnn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:25.488645+00:00
-- url     : https://prove2.me/theorems/926410e2-49ad-5a1e-a172-29325a775585
-- title:
--   WAFrac: ann Map bcris To Ann
-- statement:
--   The WAFrac construction uses the ann Map bcris To Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/AnnNormAcrisToAnnPosBig.lean#L79-L84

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
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WAFrac.annMap_bcrisToAnn (σ : Gal(PadicAlgCl p/K)) (b : BCrisPlus ℂ_[p] p) :
    (galIso σ).annMap (bcrisToAnn hσ b) = bcrisToAnn hσ (galPlus σ b) := by sorry
