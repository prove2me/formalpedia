-- Prove2me | Theorems.hex_64.hex_ed.Thm_P2M_GlobalTheory_StdPairZetaB_blk__mul_left_050026d8df53
-- name    : P2M_GlobalTheory_StdPairZetaB_blk__mul_left_050026d8df53
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:04.870482+00:00
-- url     : https://prove2.me/theorems/64ed7b2c-dbc9-532d-811a-581d6275afb4
-- title:
--   P2 M Global Theory Std Pair Zeta B blk  mul left 050026d8df53: P2 M Global Theory Std Pair Zeta B blk  mul left 050026d8df53
-- statement:
--   The P2 M Global Theory Std Pair Zeta B blk  mul left 050026d8df53 construction uses the P2 M Global Theory Std Pair Zeta B blk  mul left 050026d8df53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallFStdB.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallFStdB.lean#L28-L30

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_ca.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFStdB
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] measFvZetaB
attribute [local instance] borelFvZetaB
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.StdPairZetaB
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_StdPairZetaB_blk__mul_left_050026d8df53 {m a a' : ℕ} (M : Matrix (Fin m) (Fin m) k) (X : Matrix (Fin m) (Fin (a + a')) k) :
    blk₂ (M * X) = M * blk₂ X := by sorry

alias «GlobalTheory».«StdPairZetaB».«blk₂_mul_left» := P2M_GlobalTheory_StdPairZetaB_blk__mul_left_050026d8df53
