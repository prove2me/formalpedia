-- Prove2me | Theorems.hex_79.hex_2a.Thm_GlobalTheory_WhitBump_pInf_mem_unipB
-- name    : GlobalTheory.WhitBump.pInf_mem_unipB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:59:31.807199+00:00
-- url     : https://prove2.me/theorems/792ae139-349a-5f2f-9434-9ac5ff8bde51
-- title:
--   Whit Bump: p Inf mem unip B
-- statement:
--   The Whit Bump construction uses the p Inf mem unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdelicWhittakerEquivariantBumpMirabolic.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdelicWhittakerEquivariantBumpMirabolic.lean#L106-L109

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_5a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentMemUpperUnipotent
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_39.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTranslationMeasurePreservingStatement
import Definitions.hex_e6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactGLOfCompactInvertibleMatricesStatement
import Definitions.hex_5e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpArchimedeanFactorContDiffOnInvertibStatement
import Definitions.hex_03.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerBumpArchimedeanFactorOneNeZeroStatement
import Definitions.hex_6b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharFiniteSuperDiagonalSumIntegralStatement
import Definitions.hex_19.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpFiniteFactorPropertiesStatement
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGenericUnipotentCharacterEqArchMulFiniteStatement
import Definitions.hex_30.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicWhittakerEquivariantBumpMirabolic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.WhitBump
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem GlobalTheory.WhitBump.pInf_mem_unipB {u : GA E n} (hu : u ∈ GlobalTheory.JSW.NA E n) :
    GeneralLinearGroup.map (pInf E) u ∈ GlobalTheory.SmGL.unipB (Cinf E) (Fin n) := by sorry
