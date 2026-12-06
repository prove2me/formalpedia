-- Prove2me | Theorems.hex_ca.hex_e5.Thm_GlobalTheory_LeviHC_BlockTriLine_placeToAdeles_inclR_mul
-- name    : GlobalTheory.LeviHC.BlockTriLine.placeToAdeles_inclR_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:38:20.949294+00:00
-- url     : https://prove2.me/theorems/cae58b69-aee7-5ce0-9d12-c0b0af2d0c8d
-- title:
--   Block Tri Line: place To Adeles incl R mul
-- statement:
--   The Block Tri Line construction uses the place To Adeles incl R mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L106-L115

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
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
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.BlockTriLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {w : InfinitePlace F}

theorem GlobalTheory.LeviHC.BlockTriLine.placeToAdeles_inclR_mul (e : E) (x : w.Completion ⊗[F] E) :
    placeToAdeles F E w (inclR (F := F) w.Completion e * x) = inclR (F := F) (AF F) e * placeToAdeles F E w x := by sorry
