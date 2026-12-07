-- Prove2me | Theorems.hex_d0.hex_e8.Thm_P2M_GlobalTheory_UnipMass_CentralShift_mat_one__105fb09faadb
-- name    : P2M_GlobalTheory_UnipMass_CentralShift_mat_one__105fb09faadb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:38:40.804481+00:00
-- url     : https://prove2.me/theorems/d0e84d8c-45d7-52e1-9048-388d08dede5d
-- title:
--   P2 M Global Theory Unip Mass Central Shift mat one  105fb09faadb: P2 M Global Theory Unip Mass Central Shift mat one  105fb09faadb
-- statement:
--   The P2 M Global Theory Unip Mass Central Shift mat one  105fb09faadb construction uses the P2 M Global Theory Unip Mass Central Shift mat one  105fb09faadb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentralUnipotentTranslate.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentralUnipotentTranslate.lean#L20-L20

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

theorem P2M_GlobalTheory_UnipMass_CentralShift_mat_one__105fb09faadb {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} : mat (1 : UA σ J) = 1 := by sorry

alias «GlobalTheory».«UnipMass».«CentralShift».«mat_one'» := P2M_GlobalTheory_UnipMass_CentralShift_mat_one__105fb09faadb
