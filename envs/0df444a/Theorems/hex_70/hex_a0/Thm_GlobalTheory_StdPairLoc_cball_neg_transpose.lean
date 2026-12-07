-- Prove2me | Theorems.hex_70.hex_a0.Thm_GlobalTheory_StdPairLoc_cball_neg_transpose
-- name    : GlobalTheory.StdPairLoc.cball_neg_transpose
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:00:15.584887+00:00
-- url     : https://prove2.me/theorems/70a0c389-18ab-5838-9b75-1a3d90b9c789
-- title:
--   Std Pair Loc: cball neg transpose
-- statement:
--   The Std Pair Loc construction uses the cball neg transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L271-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L271-L280

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFrameBlocksDetAndNegTranspose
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
open GlobalTheory GlobalTheory.StdPairLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil

theorem GlobalTheory.StdPairLoc.cball_neg_transpose {k : Type} [Field k] [ValuativeRel k] {m n : ℕ} (s : kˣ) (M : Matrix (Fin m) (Fin n) k) :
    Set.indicator {M : Matrix (Fin n) (Fin m) k | ∀ i j, M i j ∈ cball s} (1 : Matrix (Fin n) (Fin m) k → ℂ) (-Mᵀ) =
      Set.indicator {M : Matrix (Fin m) (Fin n) k | ∀ i j, M i j ∈ cball s} (1 : Matrix (Fin m) (Fin n) k → ℂ) M := by sorry
