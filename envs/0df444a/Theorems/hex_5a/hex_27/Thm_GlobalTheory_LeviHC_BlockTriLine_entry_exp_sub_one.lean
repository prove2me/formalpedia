-- Prove2me | Theorems.hex_5a.hex_27.Thm_GlobalTheory_LeviHC_BlockTriLine_entry_exp_sub_one
-- name    : GlobalTheory.LeviHC.BlockTriLine.entry_exp_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:36:25.215016+00:00
-- url     : https://prove2.me/theorems/5a270091-669d-5e34-8e54-7cec3fe435e6
-- title:
--   Block Tri Line: entry exp sub one
-- statement:
--   The Block Tri Line construction uses the entry exp sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L13-L40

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
open NormedSpace

theorem GlobalTheory.LeviHC.BlockTriLine.entry_exp_sub_one {m : ℕ} (b : Fin m → ℕ) (s : ℕ) (W : Matrix (Fin m) (Fin m) ℂ)
    (hW : ∀ i j, b j < b i + s → W i j = 0) : ∀ i j, b j < b i + s → (exp W - 1) i j = 0 := by sorry
