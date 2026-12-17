-- Prove2me | Theorems.hex_ac.hex_88.Thm_GlobalTheory_qeRing_of_finiteType_int
-- name    : GlobalTheory.qeRing_of_finiteType_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:51:39.332236+00:00
-- url     : https://prove2.me/theorems/ac886293-ee93-5b9b-bd05-2bc8eca42a0b
-- title:
--   Global Theory: qe Ring of finite Type int
-- statement:
--   The Global Theory construction uses the qe Ring of finite Type int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QeRingOfFiniteTypeInt.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QeRingOfFiniteTypeInt.lean#L12-L29

import Mathlib
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_af.hex_23.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinTypeQE
import Definitions.hex_dc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeomRegFibOfIsRegularRingTensorEssFiniteTypeStatement
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingEssFiniteTypeIntStatement
import Definitions.hex_25.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularQuotientNearPrimeFiniteTypeIntStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRegularLocusOfNagataStatement
import Definitions.hex_6c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QeRingOfFiniteTypeInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct ReciprocityTheory.AnForm.R
open GlobalTheory

theorem GlobalTheory.qeRing_of_finiteType_int : ∀ (A : Type) [CommRing A] [Algebra.FiniteType ℤ A], FinalTheorems.QERing A := by sorry
