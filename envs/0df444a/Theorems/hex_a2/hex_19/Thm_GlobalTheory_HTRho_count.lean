-- Prove2me | Theorems.hex_a2.hex_19.Thm_GlobalTheory_HTRho_count
-- name    : GlobalTheory.HTRho.count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:14:33.083176+00:00
-- url     : https://prove2.me/theorems/a2197a12-1418-53cc-87e2-3ed7971a463f
-- title:
--   HTRho: count
-- statement:
--   The HTRho construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRhoPartDeformationDim.lean#L98-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRhoPartDeformationDim.lean#L98-L147

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMapEqOfKerEq
import Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructureStatement
import Definitions.hex_69.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFirstDeRhamHomologyHodgeFiltrationOfFieldStatement
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_d8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKsSubMapClsEqHomOStatement
import Definitions.hex_d8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceQuotientActionTopStatement
import Definitions.hex_e3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerFormApplyStatement
import Definitions.hex_1d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEquivariantHomEqAugmentationQuotientStatement
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoidAlgebraActionViaRingActionApplyStatement
import Definitions.hex_7f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFinrankDeRhamQuotientCharacterStatement
import Definitions.hex_df.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRhoPartLieDeRhamQuotientStatement
import Definitions.hex_34.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHomHarrisTaylorOrderMoritaStatement
import Definitions.hex_8f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRhoPartDeformationDim
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b7.hex_73.Thm_GlobalTheory_MatCount_count
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTRho
open Module GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
universe v
variable {k O C : Type*} {H : Type v} [Field k] [AddCommGroup H] [Module k H] [Ring O] [CommRing C] [Algebra C O]

theorem GlobalTheory.HTRho.count {ι : Type*} [Fintype ι] [FiniteDimensional k H] (σ : O →+* Module.End k H)
    (χ : ι → C →+* k) (hχ : Function.Injective χ) (Fil : Submodule k H) (hFil : ∀ a, ∀ x ∈ Fil, σ a x ∈ Fil)
    (ω : C) (r₀ r₁ : k) (hr : r₀ ≠ r₁)
    (hω : (σ (algebraMap C O ω) - r₀ • 1) * (σ (algebraMap C O ω) - r₁ • 1) = 0) (hχω : ∀ i, χ i ω = r₀)
    (m n : ℕ) (hm : 0 < m)
    (hrank : ∀ i, finrank k (H ⧸ mSub σ (χ i) ⊤) = m * n)
    (hJ : jSub σ χ ⊤ ≤ Fil ⊔ LinearMap.range (σ (algebraMap C O ω) - r₀ • 1))
    (hlie : ∀ i, finrank k (H ⧸ ((Fil ⊔ LinearMap.range (σ (algebraMap C O ω) - r₀ • 1)) ⊔ mSub σ (χ i) ⊤)) = m)
    (hmor : ∀ i (X Y : Type v) [AddCommGroup X] [Module k X] [FiniteDimensional k X] [AddCommGroup Y] [Module k Y]
      [FiniteDimensional k Y] (σX : O →+* Module.End k X) (σY : O →+* Module.End k Y),
      (∀ c, σX (algebraMap C O c) = χ i c • 1) → (∀ c, σY (algebraMap C O c) = χ i c • 1) →
      m ^ 2 * finrank k (homO σX σY) = finrank k X * finrank k Y) :
    KSDim σ 0 (Fil ⊔ LinearMap.range (σ (algebraMap C O ω) - r₀ • 1))
      (jSub σ χ (LinearMap.range (σ (algebraMap C O ω) - r₁ • 1))) (Fintype.card ι * (n - 1)) := by sorry
