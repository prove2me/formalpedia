-- Prove2me | Theorems.hex_99.hex_21.Thm_GlobalTheory_PlaneIdeal_form_smul_left
-- name    : GlobalTheory.PlaneIdeal.form_smul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:03.756432+00:00
-- url     : https://prove2.me/theorems/9921277b-9857-5794-9ecc-ccf7f649595e
-- title:
--   Plane Ideal: form smul left
-- statement:
--   The Plane Ideal construction uses the form smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprimeLt.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprimeLt.lean#L59-L61

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_68.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsExactIdeal
import Definitions.hex_28.hex_99.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HCFFromRecipA
import Definitions.hex_0c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeLt
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_c6.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_form
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneIdeal
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PlaneIdeal.form_smul_left (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (c : E) (a b : Fin n → E) :
    form σ J (c • a) b = c * form σ J a b := by sorry
