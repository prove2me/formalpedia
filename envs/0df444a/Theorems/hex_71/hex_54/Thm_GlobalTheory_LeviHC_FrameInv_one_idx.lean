-- Prove2me | Theorems.hex_71.hex_54.Thm_GlobalTheory_LeviHC_FrameInv_one_idx
-- name    : GlobalTheory.LeviHC.FrameInv.one_idx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:38:29.873727+00:00
-- url     : https://prove2.me/theorems/7154e6e5-3248-543f-9a4f-921e8d764145
-- title:
--   Frame Inv: one idx
-- statement:
--   The Frame Inv construction uses the one idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicFirst.lean#L34-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicFirst.lean#L34-L59

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_b1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicFirst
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.FrameInv
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.LeviHC.FrameInv.one_idx {n₁ : ℕ} (i j : Fin (1 + n₁ + 1)) :
    (1 : Matrix (Fin n₁ ⊕ Fin 2) (Fin n₁ ⊕ Fin 2) E) (idx n₁ i) (idx n₁ j) = (1 : Matrix _ _ E) i j := by sorry
