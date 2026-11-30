-- Prove2me | Theorems.hex_64.hex_13.Thm_GlobalTheory_ProdFundDom_isFundamentalDomain_prod
-- name    : GlobalTheory.ProdFundDom.isFundamentalDomain_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:29:19.128224+00:00
-- url     : https://prove2.me/theorems/64130488-2edd-50e7-9e56-23c598570d68
-- title:
--   Prod Fund Dom: is Fundamental Domain prod
-- statement:
--   The Prod Fund Dom construction uses the is Fundamental Domain prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularQuotientIntegralFormula.lean#L11-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularQuotientIntegralFormula.lean#L11-L49

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_fa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularQuotientIntegralFormula
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ProdFundDom

theorem GlobalTheory.ProdFundDom.isFundamentalDomain_prod {T L : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] [Group L] [MeasurableSpace L]
    (ΓT : Subgroup T) [DiscreteTopology ΓT] (ΓL : Subgroup L)
    (ν : Measure T) [SFinite ν] (μ₁ : Measure L) [SFinite μ₁] {𝓕₁ : Set L}
    (h₁ : IsFundamentalDomain ΓL 𝓕₁ μ₁) :
    IsFundamentalDomain (ΓT.prod ΓL) (AutomorphicL2Unitary.stdDom ΓT ×ˢ 𝓕₁) (ν.prod μ₁) := by sorry
