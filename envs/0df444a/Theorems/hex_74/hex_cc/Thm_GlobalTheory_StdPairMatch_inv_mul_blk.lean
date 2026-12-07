-- Prove2me | Theorems.hex_74.hex_cc.Thm_GlobalTheory_StdPairMatch_inv_mul_blk
-- name    : GlobalTheory.StdPairMatch.inv_mul_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:04:21.446204+00:00
-- url     : https://prove2.me/theorems/74cc9483-af45-5cc2-8342-55eb06b2eb2c
-- title:
--   Std Pair Match: inv mul blk
-- statement:
--   The Std Pair Match construction uses the inv mul blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairLocalZetaMatchNeZero.lean#L292-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairLocalZetaMatchNeZero.lean#L292-L303

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_0b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairLocalZetaMatchNeZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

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
noncomputable section
open GlobalTheory GlobalTheory.StdPairMatch
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil Matrix
variable {k : Type} [Field k]

theorem GlobalTheory.StdPairMatch.inv_mul_blk {a a' : ℕ} {X : Matrix (Fin a) (Fin (a + a')) k} {Y : Matrix (Fin a') (Fin (a + a')) k}
    (hXY : blk₁ Y * (blk₁ X)ᵀ + blk₂ Y * (blk₂ X)ᵀ = 0) {g₀ : GL (Fin a) k} {g₁ : GL (Fin a') k}
    (hg₀ : g₀.val = blk₁ X) (hg₁ : g₁.val = blk₂ Y) :
    (g₁⁻¹).val * blk₁ Y = -((g₀⁻¹).val * blk₂ X)ᵀ := by sorry
