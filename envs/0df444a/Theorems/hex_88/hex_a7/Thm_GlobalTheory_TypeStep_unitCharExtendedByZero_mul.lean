-- Prove2me | Theorems.hex_88.hex_a7.Thm_GlobalTheory_TypeStep_unitCharExtendedByZero_mul
-- name    : GlobalTheory.TypeStep.unitCharExtendedByZero_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:47:50.864483+00:00
-- url     : https://prove2.me/theorems/88a7e820-cc82-5fe1-9d10-cf123f2622a1
-- title:
--   Type Step: unit Char Extended By Zero mul
-- statement:
--   The Type Step construction uses the unit Char Extended By Zero mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypeDimensionAndLocalIntegralsDegreeOne.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypeDimensionAndLocalIntegralsDegreeOne.lean#L85-L94

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
variable {F : Type} [Field F] {r c : ℕ}

theorem GlobalTheory.TypeStep.unitCharExtendedByZero_mul (δ : Fˣ →* ℂˣ) (x y : F) : chi0 δ (x * y) = chi0 δ x * chi0 δ y := by sorry
