-- Prove2me | Theorems.hex_d5.hex_9c.Thm_GlobalTheory_Mem_Base_ValIn_characterValues_mem_fixedField
-- name    : GlobalTheory.Mem.Base.ValIn.characterValues_mem_fixedField
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:54:26.149129+00:00
-- url     : https://prove2.me/theorems/d59ce598-6fd9-591d-b4e1-6842394c7c4a
-- title:
--   Val In: character Values mem fixed Field
-- statement:
--   The Val In construction uses the character Values mem fixed Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L621-L627
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L621-L627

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Base
open Fld
variable (B : Base)
variable (D : FieldDat B.toPre) (C : Chars B.toPre) (c M : ℕ)
variable {B D C c M}

theorem GlobalTheory.Mem.Base.ValIn.characterValues_mem_fixedField (h : B.ValIn C) :
    (∀ j, (C.mu0 j).ValuesIn 0 B.AutomorphicRingToComplex) ∧ C.eta.ValuesIn (1 / 2) B.AutomorphicRingToComplex ∧ C.chiPsi.ValuesIn 0 B.AutomorphicRingToComplex ∧
      C.del.ValuesIn 0 B.AutomorphicRingToComplex ∧ C.del'.ValuesIn 0 B.AutomorphicRingToComplex := by sorry
