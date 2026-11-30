-- Prove2me | Theorems.hex_cb.hex_30.Thm_GlobalTheory_Mem_Fld_discField_le_iff
-- name    : GlobalTheory.Mem.Fld.discField_le_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:57:15.090433+00:00
-- url     : https://prove2.me/theorems/cb30103d-953a-5d98-a195-d323aaf27462
-- title:
--   Fld: disc Field le iff
-- statement:
--   The Fld construction uses the disc Field le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L349-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L349-L353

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
variable (d : ℕ) {F : IntermediateField ℚ ℂ} (A : WeierstrassCurve F)

theorem GlobalTheory.Mem.Fld.discField_le_iff {M : IntermediateField ℚ ℂ} : discField d A ≤ M ↔
    sqrtNegNat d ∈ M ∧ F ≤ M ∧ torsionCoords (A.baseChange ℂ) 12 ⊆ M ∧ ∀ z : ℂ, z ^ 12 = (A.Δ : ℂ) → z ∈ M := by sorry
