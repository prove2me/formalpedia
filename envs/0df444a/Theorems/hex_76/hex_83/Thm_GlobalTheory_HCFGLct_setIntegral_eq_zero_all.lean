-- Prove2me | Theorems.hex_76.hex_83.Thm_GlobalTheory_HCFGLct_setIntegral_eq_zero_all
-- name    : GlobalTheory.HCFGLct.setIntegral_eq_zero_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:15:42.601675+00:00
-- url     : https://prove2.me/theorems/7683ec98-b724-5d1e-bc3d-cccbe0f9faf7
-- title:
--   HCFGLct: set Integral eq zero all
-- statement:
--   The HCFGLct construction uses the set Integral eq zero all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalFormsSpanLevel.lean#L30-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalFormsSpanLevel.lean#L30-L57

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparatingFiniteDimensionalFunctions
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainRationalBlockUnipotentGL
import Definitions.hex_d3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalConstTerm
import Definitions.hex_cf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsSpanLevel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
open GlobalTheory GlobalTheory.HCFGLct
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCFGLct.setIntegral_eq_zero_all {r : ℕ} [m : MeasurableSpace (BlockIx a r → Ad E)] [hm : BorelSpace (BlockIx a r → Ad E)]
    (μ₀ : Measure (BlockIx a r → Ad E)) (𝓕₀ : Set (BlockIx a r → Ad E)) (hμ₀ : μ₀.IsAddHaarMeasure)
    (h𝓕₀ : IsAddFundamentalDomain (ratN E a r) 𝓕₀ μ₀) (φ : GA E a → ℂ) (hl : ∀ γ g, φ (ratGL E a γ * g) = φ g)
    (hz : ∀ g, ∫ x in 𝓕₀, φ (unip x * g) ∂μ₀ = 0) :
    ∀ [m' : MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E))
      (𝓕 : Set (BlockIx a r → Ad E)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratN E a r) 𝓕 μ →
      ∀ g, ∫ x in 𝓕, φ (unip x * g) ∂μ = 0 := by sorry
