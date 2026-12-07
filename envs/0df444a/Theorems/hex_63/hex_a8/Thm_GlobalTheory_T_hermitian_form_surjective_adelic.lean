-- Prove2me | Theorems.hex_63.hex_a8.Thm_GlobalTheory_T_hermitian_form_surjective_adelic
-- name    : GlobalTheory.T.hermitian_form_surjective_adelic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:07.347243+00:00
-- url     : https://prove2.me/theorems/63a8351d-70d3-512c-a7ff-b6ed8d43db8f
-- title:
--   T: hermitian form surjective adelic
-- statement:
--   The T construction uses the hermitian form surjective adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormSurjectiveAdelicStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormSurjectiveAdelicStatement.lean#L13-L14

import Mathlib
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormSurjectiveAdelic
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormSurjectiveAdelicStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_form_surjective_adelic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n r s : ℕ) (X : Spc F E n), B.IsGood σ → X.IsHerm σ B r s → ∀ z : Fin n → AE F E, ∃ y : Fin n → AE F E, (incM F X.J *ᵥ fun k => cA σ (y k)) = z := by sorry
