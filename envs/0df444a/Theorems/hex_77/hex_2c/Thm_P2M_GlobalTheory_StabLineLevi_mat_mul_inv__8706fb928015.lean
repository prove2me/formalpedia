-- Prove2me | Theorems.hex_77.hex_2c.Thm_P2M_GlobalTheory_StabLineLevi_mat_mul_inv__8706fb928015
-- name    : P2M_GlobalTheory_StabLineLevi_mat_mul_inv__8706fb928015
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:46:15.694822+00:00
-- url     : https://prove2.me/theorems/772c5e74-0445-5529-9790-f1d491880d11
-- title:
--   P2 M Global Theory Stab Line Levi mat mul inv  8706fb928015: P2 M Global Theory Stab Line Levi mat mul inv  8706fb928015
-- statement:
--   The P2 M Global Theory Stab Line Levi mat mul inv  8706fb928015 construction uses the P2 M Global Theory Stab Line Levi mat mul inv  8706fb928015 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L145-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L145-L145

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_StabLineLevi_mat_mul_inv__8706fb928015 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a : UA σ J) : mat a * mat a⁻¹ = 1 := by sorry

alias «GlobalTheory».«StabLineLevi».«mat_mul_inv'» := P2M_GlobalTheory_StabLineLevi_mat_mul_inv__8706fb928015
