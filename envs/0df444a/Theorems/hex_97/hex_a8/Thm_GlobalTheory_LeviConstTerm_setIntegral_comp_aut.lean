-- Prove2me | Theorems.hex_97.hex_a8.Thm_GlobalTheory_LeviConstTerm_setIntegral_comp_aut
-- name    : GlobalTheory.LeviConstTerm.setIntegral_comp_aut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:13.863611+00:00
-- url     : https://prove2.me/theorems/97a879bd-70ed-5662-8450-ec68757d0dfb
-- title:
--   Levi Const Term: set Integral comp aut
-- statement:
--   The Levi Const Term construction uses the set Integral comp aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L9-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L9-L43

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.LeviConstTerm

theorem GlobalTheory.LeviConstTerm.setIntegral_comp_aut {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : AddSubgroup G) [Countable Γ] (μ : Measure G) [μ.IsAddHaarMeasure] (𝓕 : Set G)
    (h𝓕 : IsAddFundamentalDomain Γ 𝓕 μ) (h1 : μ 𝓕 = 1) (T : G ≃ₜ+ G) (hT : ∀ x ∈ Γ, T x ∈ Γ)
    (hT' : ∀ x ∈ Γ, T.symm x ∈ Γ) (h : G → ℂ) (hinv : ∀ (γ : Γ) (x : G), h (γ +ᵥ x) = h x) :
    ∫ x in 𝓕, h (T x) ∂μ = ∫ x in 𝓕, h x ∂μ := by sorry
