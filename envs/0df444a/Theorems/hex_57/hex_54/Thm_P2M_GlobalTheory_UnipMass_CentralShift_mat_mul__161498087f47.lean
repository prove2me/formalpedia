-- Prove2me | Theorems.hex_57.hex_54.Thm_P2M_GlobalTheory_UnipMass_CentralShift_mat_mul__161498087f47
-- name    : P2M_GlobalTheory_UnipMass_CentralShift_mat_mul__161498087f47
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:36:59.418057+00:00
-- url     : https://prove2.me/theorems/5754f5dc-8e81-5578-b99f-e10e4e3d6a5e
-- title:
--   P2 M Global Theory Unip Mass Central Shift mat mul  161498087f47: P2 M Global Theory Unip Mass Central Shift mat mul  161498087f47
-- statement:
--   The P2 M Global Theory Unip Mass Central Shift mat mul  161498087f47 construction uses the P2 M Global Theory Unip Mass Central Shift mat mul  161498087f47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentralUnipotentTranslate.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentralUnipotentTranslate.lean#L17-L18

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

theorem P2M_GlobalTheory_UnipMass_CentralShift_mat_mul__161498087f47 {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g g' : UA σ J) :
    mat (g * g') = mat g * mat g' := by sorry

alias «GlobalTheory».«UnipMass».«CentralShift».«mat_mul'» := P2M_GlobalTheory_UnipMass_CentralShift_mat_mul__161498087f47
