-- Prove2me | Theorems.hex_c7.hex_61.Thm_GlobalTheory_CuspRep_constTerm_unip_invariant
-- name    : GlobalTheory.CuspRep.constTerm_unip_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:38:43.603725+00:00
-- url     : https://prove2.me/theorems/c761c9ac-ccc9-5844-b701-549ed1ef5693
-- title:
--   Cusp Rep: const Term unip invariant
-- statement:
--   The Cusp Rep construction uses the const Term unip invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFundamentalDomainUnipotent.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFundamentalDomainUnipotent.lean#L7-L38

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_d3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFundamentalDomainUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep

theorem GlobalTheory.CuspRep.constTerm_unip_invariant : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E)) (𝓕 : Set (BlockIx a r → Ad E)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratN E a r) 𝓕 μ → ∀ f : GA E a → ℂ, (∀ γ g, f (ratGL E a γ * g) = f g) → ∀ (y : BlockIx a r → Ad E) (g : GA E a), ∫ x in 𝓕, f (unip x * (unip y * g)) ∂μ = ∫ x in 𝓕, f (unip x * g) ∂μ := by sorry
