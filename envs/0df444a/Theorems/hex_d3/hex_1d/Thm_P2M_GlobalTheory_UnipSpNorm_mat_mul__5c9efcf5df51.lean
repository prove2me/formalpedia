-- Prove2me | Theorems.hex_d3.hex_1d.Thm_P2M_GlobalTheory_UnipSpNorm_mat_mul__5c9efcf5df51
-- name    : P2M_GlobalTheory_UnipSpNorm_mat_mul__5c9efcf5df51
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:34.892803+00:00
-- url     : https://prove2.me/theorems/d31d0a1b-486d-5986-aa40-88463f9e4ac1
-- title:
--   P2 M Global Theory Unip Sp Norm mat mul  5c9efcf5df51: P2 M Global Theory Unip Sp Norm mat mul  5c9efcf5df51
-- statement:
--   The P2 M Global Theory Unip Sp Norm mat mul  5c9efcf5df51 construction uses the P2 M Global Theory Unip Sp Norm mat mul  5c9efcf5df51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitUnipotent.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitUnipotent.lean#L21-L21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_a5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitUnipotent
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
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.UnipSpNorm
open GlobalTheory.ThKLiftCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_UnipSpNorm_mat_mul__5c9efcf5df51 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g h : UA σ J) : mat (g * h) = mat g * mat h := by sorry

alias «GlobalTheory».«UnipSpNorm».«mat_mul'» := P2M_GlobalTheory_UnipSpNorm_mat_mul__5c9efcf5df51
