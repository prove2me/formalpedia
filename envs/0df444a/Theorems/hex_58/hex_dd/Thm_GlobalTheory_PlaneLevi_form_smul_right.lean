-- Prove2me | Theorems.hex_58.hex_dd.Thm_GlobalTheory_PlaneLevi_form_smul_right
-- name    : GlobalTheory.PlaneLevi.form_smul_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:36:58.797782+00:00
-- url     : https://prove2.me/theorems/58dd6e60-3e07-5e79-8c86-04f50acebc7a
-- title:
--   Plane Levi: form smul right
-- statement:
--   The Plane Levi construction uses the form smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryScalingVector.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryScalingVector.lean#L34-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLevi
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.PlaneLevi.form_smul_right (c : E) (u v : Fin n → E) : form σ J u (c • v) = σ c * form σ J u v := by sorry
