-- Prove2me | Theorems.hex_a4.hex_c8.Thm_P2M_GlobalTheory_Mem_Fld_FieldDat_M__le_Om_1c5bc33421c7
-- name    : P2M_GlobalTheory_Mem_Fld_FieldDat_M__le_Om_1c5bc33421c7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:13.535949+00:00
-- url     : https://prove2.me/theorems/a4c82f91-5a9c-5647-87bd-c879c9feedfe
-- title:
--   P2 M Global Theory Mem Fld Field Dat M  le Om 1c5bc33421c7: P2 M Global Theory Mem Fld Field Dat M  le Om 1c5bc33421c7
-- statement:
--   The P2 M Global Theory Mem Fld Field Dat M  le Om 1c5bc33421c7 construction uses the P2 M Global Theory Mem Fld Field Dat M  le Om 1c5bc33421c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L477-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L477-L477

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld
open GlobalTheory.Mem.Fld.FieldDat
variable {P : Pre} (D : FieldDat P)

theorem P2M_GlobalTheory_Mem_Fld_FieldDat_M__le_Om_1c5bc33421c7 : D.M' ≤ D.Om := by sorry

alias «GlobalTheory».«Mem».«Fld».«FieldDat».«M'_le_Om» := P2M_GlobalTheory_Mem_Fld_FieldDat_M__le_Om_1c5bc33421c7
