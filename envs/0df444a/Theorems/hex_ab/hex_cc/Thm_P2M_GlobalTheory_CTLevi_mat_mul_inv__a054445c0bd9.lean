-- Prove2me | Theorems.hex_ab.hex_cc.Thm_P2M_GlobalTheory_CTLevi_mat_mul_inv__a054445c0bd9
-- name    : P2M_GlobalTheory_CTLevi_mat_mul_inv__a054445c0bd9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:53.160615+00:00
-- url     : https://prove2.me/theorems/abcc8a81-8939-5287-becc-1de0dfa83851
-- title:
--   P2 M Global Theory CTLevi mat mul inv  a054445c0bd9: P2 M Global Theory CTLevi mat mul inv  a054445c0bd9
-- statement:
--   The P2 M Global Theory CTLevi mat mul inv  a054445c0bd9 construction uses the P2 M Global Theory CTLevi mat mul inv  a054445c0bd9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermUnipotentIntegralBis.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermUnipotentIntegralBis.lean#L15-L17

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_38.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBis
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
noncomputable section
open GlobalTheory GlobalTheory.CTLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_CTLevi_mat_mul_inv__a054445c0bd9 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) : mat g * mat g⁻¹ = 1 := by sorry

alias «GlobalTheory».«CTLevi».«mat_mul_inv'» := P2M_GlobalTheory_CTLevi_mat_mul_inv__a054445c0bd9
