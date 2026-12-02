-- Prove2me | Theorems.hex_a0.hex_b8.Thm_GlobalTheory_EtC_FiniteTypeApprox_eq_zero_of_isZero
-- name    : GlobalTheory.EtC.FiniteTypeApprox.eq_zero_of_isZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:37:20.537251+00:00
-- url     : https://prove2.me/theorems/a0b81076-01df-516a-9976-b233d0caebbd
-- title:
--   Finite Type Approx: eq zero of is Zero
-- statement:
--   The Finite Type Approx construction uses the eq zero of is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyInjectiveOfIsoOnFiniteTypeRings.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyInjectiveOfIsoOnFiniteTypeRings.lean#L34-L36

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexCohomologyCommutesWithFilteredColimitsStatement
import Definitions.hex_6c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicPropertiesStatement
import Definitions.hex_cd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsAddCommGrpIffElementsStatement
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitFiniteTypeIntRings
import Definitions.hex_57.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyInjectiveOfIsoOnFiniteTypeRings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FiniteTypeApprox

theorem GlobalTheory.EtC.FiniteTypeApprox.eq_zero_of_isZero {X : AddCommGrpCat.{1}} (h : IsZero X) (x : X) : x = 0 := by sorry
