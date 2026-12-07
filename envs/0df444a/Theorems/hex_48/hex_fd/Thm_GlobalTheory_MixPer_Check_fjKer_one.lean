-- Prove2me | Theorems.hex_48.hex_fd.Thm_GlobalTheory_MixPer_Check_fjKer_one
-- name    : GlobalTheory.MixPer.Check.fjKer_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:50:41.045385+00:00
-- url     : https://prove2.me/theorems/48fd9fef-be66-5dd1-98be-e5d0ee6ea81a
-- title:
--   Check: fj Ker one
-- statement:
--   The Check construction uses the fj Ker one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L215-L218

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}

theorem GlobalTheory.MixPer.Check.fjKer_one (ψ : AddChar (AF D.host.F) ℂ) {W W₀ V₀ A L : HSp D} {ρ : ℕ} (dW : HypDec W W₀ ρ) (o : OrthDec V₀ A L) (ζ)
    (om : Om V₀ W₀) (Ξ) (h₀ : GA D A) (h : GA D W₀) :
    fjKer ψ dW o ζ om Ξ h₀ 1 h = thetaKO om (o.emb (h₀, 1)) h Ξ := by sorry
