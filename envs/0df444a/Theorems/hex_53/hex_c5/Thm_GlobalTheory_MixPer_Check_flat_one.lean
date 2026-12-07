-- Prove2me | Theorems.hex_53.hex_c5.Thm_GlobalTheory_MixPer_Check_flat_one
-- name    : GlobalTheory.MixPer.Check.flat_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:50:41.031374+00:00
-- url     : https://prove2.me/theorems/53c521fa-3939-5dbf-ae8e-fbd721ab5c7c
-- title:
--   Check: flat one
-- statement:
--   The Check construction uses the flat one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L205-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L205-L213

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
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

theorem GlobalTheory.MixPer.Check.flat_one (ψ : AddChar (AF D.host.F) ℂ) {V V₀ W W₀ A L : HSp D} (dV : HypDec V V₀ 1) (o : OrthDec V₀ A L) (ζ)
    (dW : HypDec W W₀ 1) (μS 𝓕S μT 𝓕T) (Ψ : WO V W → ℂ) :
    flat ψ dV o ζ dW μS 𝓕S μT 𝓕T (Measure.dirac 1) Ψ = evalZero ψ dV o ζ dW μS 𝓕S μT 𝓕T Ψ := by sorry
