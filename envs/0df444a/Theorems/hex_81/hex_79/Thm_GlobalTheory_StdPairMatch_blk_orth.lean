-- Prove2me | Theorems.hex_81.hex_79.Thm_GlobalTheory_StdPairMatch_blk_orth
-- name    : GlobalTheory.StdPairMatch.blk_orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:02:38.820504+00:00
-- url     : https://prove2.me/theorems/81796ff2-0533-5d8a-b90d-573b0a0f34d8
-- title:
--   Std Pair Match: blk orth
-- statement:
--   The Std Pair Match construction uses the blk orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairLocalZetaMatchNeZero.lean#L281-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairLocalZetaMatchNeZero.lean#L281-L290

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

theorem GlobalTheory.StdPairMatch.blk_orth {a a' : ℕ} (h : GL (Fin (a + a')) k) :
    blk₁ (Y0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ _) * h.val) *
        (blk₁ (X0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ _) * (invT h).val))ᵀ +
      blk₂ (Y0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ _) * h.val) *
        (blk₂ (X0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ _) * (invT h).val))ᵀ = 0 := by sorry
