-- Prove2me | Theorems.hex_8e.hex_56.Thm_GlobalTheory_Mem_Fld_listField_le_iff
-- name    : GlobalTheory.Mem.Fld.listField_le_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:34:17.900659+00:00
-- url     : https://prove2.me/theorems/8e565c1c-17a1-4c62-9bba-788b08cd8c9c
-- title:
--   Fld: list Field le iff
-- statement:
--   The Fld construction uses the list Field le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L504-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L504-L507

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

theorem GlobalTheory.Mem.Fld.listField_le_iff {P : Pre} (D : FieldDat P) (C : Chars P) {N : IntermediateField ℚ ℂ} :
    listField D C ≤ N ↔ imField P.host.φ₀ ≤ N ∧ D.M' ≤ N ∧ D.ray ≤ N ∧ rootsField P ≤ N ∧ charField C ≤ N ∧
      ∀ j, 1 ≤ j → j ≤ P.R.m → D.KPsi j ≤ N := by sorry
