-- Prove2me | Theorems.hex_93.hex_88.Thm_GlobalTheory_LeviEmbHC_exp_sandwich
-- name    : GlobalTheory.LeviEmbHC.exp_sandwich
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:37:14.173078+00:00
-- url     : https://prove2.me/theorems/93887930-ba4c-5914-9177-974f25fee758
-- title:
--   Levi Emb HC: exp sandwich
-- statement:
--   The Levi Emb HC construction uses the exp sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecond.lean#L18-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicSecond.lean#L18-L48

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_9d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecond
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
open GlobalTheory GlobalTheory.LeviEmbHC
open Matrix GlobalTheory.DoubledPlaneEmb
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.LeviEmbHC.exp_sandwich {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix m k ℂ) (B : Matrix k m ℂ) (hBA : B * A = 1) (X : Matrix k k ℂ) :
    NormedSpace.exp (A * X * B) = extM A B (NormedSpace.exp X) := by sorry
