-- Prove2me | Theorems.hex_60.hex_2c.Thm_P2M_GlobalTheory_UnipMass_CentralShift_mat_inv_mul__a2519c20b738
-- name    : P2M_GlobalTheory_UnipMass_CentralShift_mat_inv_mul__a2519c20b738
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:37:55.495274+00:00
-- url     : https://prove2.me/theorems/602cd2f8-eabb-544d-bed4-f0132f22794d
-- title:
--   P2 M Global Theory Unip Mass Central Shift mat inv mul  a2519c20b738: P2 M Global Theory Unip Mass Central Shift mat inv mul  a2519c20b738
-- statement:
--   The P2 M Global Theory Unip Mass Central Shift mat inv mul  a2519c20b738 construction uses the P2 M Global Theory Unip Mass Central Shift mat inv mul  a2519c20b738 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentralUnipotentTranslate.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentralUnipotentTranslate.lean#L22-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_1e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralUnipotentTranslate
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
open GlobalTheory GlobalTheory.UnipMass GlobalTheory.UnipMass.CentralShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_UnipMass_CentralShift_mat_inv_mul__a2519c20b738 {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) :
    mat g⁻¹ * mat g = 1 := by sorry

alias «GlobalTheory».«UnipMass».«CentralShift».«mat_inv_mul'» := P2M_GlobalTheory_UnipMass_CentralShift_mat_inv_mul__a2519c20b738
