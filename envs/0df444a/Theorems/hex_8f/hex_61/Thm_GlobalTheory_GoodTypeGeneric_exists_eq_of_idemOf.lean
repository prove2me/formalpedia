-- Prove2me | Theorems.hex_8f.hex_61.Thm_GlobalTheory_GoodTypeGeneric_exists_eq_of_idemOf
-- name    : GlobalTheory.GoodTypeGeneric.exists_eq_of_idemOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:41:32.344627+00:00
-- url     : https://prove2.me/theorems/8f6128cd-1e00-5094-9e87-b4387039468d
-- title:
--   Good Type Generic: exists eq of idem Of
-- statement:
--   The Good Type Generic construction uses the exists eq of idem Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChiIdemMulLvlIdemBaseNeZero.lean#L103-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChiIdemMulLvlIdemBaseNeZero.lean#L103-L145

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_a9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffChiIdemMul
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Definitions.hex_31.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspIndProdCharOfIsProdCuspChar
import Definitions.hex_58.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsSemisimpleParameterGLFiniteField
import Definitions.hex_64.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharIsCuspidalOfMinpolyOfParam
import Definitions.hex_df.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToPartFrob
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularPrimitiveCharacters
import Definitions.hex_4a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCharsGoodFamilyOfProductIrreducible
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceCompLeftFunLeft
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
import Definitions.hex_4b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiIdemMulLvlIdemBaseNeZero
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
open GlobalTheory GlobalTheory.GoodTypeGeneric
open GlobalTheory.BI Formalism.L2.DIV

theorem GlobalTheory.GoodTypeGeneric.exists_eq_of_idemOf {K G ι : Type} [Field K] [CharZero K] [Group G] [Fintype G] (emb : K →+* ℂ)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (Y : Finset ι) (t : ι → G → ℂ) (ht : ∀ i ∈ Y, IsChar ℂ ℂ (t i))
    (h : ∀ g, emb ((idemOf X).coeff g) = ∑ i ∈ Y, t i 1 / (Nat.card G : ℂ) * t i g⁻¹) {χ : G → K} (hχ : χ ∈ X) :
    ∃ i ∈ Y, ∀ g, emb (χ g) = t i g := by sorry
