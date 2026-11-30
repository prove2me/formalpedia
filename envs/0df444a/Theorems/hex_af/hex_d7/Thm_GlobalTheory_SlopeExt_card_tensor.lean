-- Prove2me | Theorems.hex_af.hex_d7.Thm_GlobalTheory_SlopeExt_card_tensor
-- name    : GlobalTheory.SlopeExt.card_tensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:56:29.551132+00:00
-- url     : https://prove2.me/theorems/afd7d612-0b7d-55f4-a6c1-4d3395351386
-- title:
--   Slope Ext: card tensor
-- statement:
--   The Slope Ext construction uses the card tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeSlopeSqSpan.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeSlopeSqSpan.lean#L14-L34

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeExt

theorem GlobalTheory.SlopeExt.card_tensor (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    {M : Type} [AddCommGroup M] [Module (𝓞 K) M] (h : IsFiniteLength (𝓞 K) M) :
    Nat.card (𝓞 K' ⊗[𝓞 K] M) = Nat.card M ^ finrank K K' := by sorry
