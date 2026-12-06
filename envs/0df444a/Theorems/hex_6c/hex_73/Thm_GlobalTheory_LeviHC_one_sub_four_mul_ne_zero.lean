-- Prove2me | Theorems.hex_6c.hex_73.Thm_GlobalTheory_LeviHC_one_sub_four_mul_ne_zero
-- name    : GlobalTheory.LeviHC.one_sub_four_mul_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:20.016321+00:00
-- url     : https://prove2.me/theorems/6c737464-ca85-5505-8c95-ddfa2168d1e6
-- title:
--   Levi HC: one sub four mul ne zero
-- statement:
--   The Levi HC construction uses the one sub four mul ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicThird.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingHyperbolicThird.lean#L31-L33

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicThird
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
open GlobalTheory GlobalTheory.LeviHC
open Matrix

theorem GlobalTheory.LeviHC.one_sub_four_mul_ne_zero {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hab : a + b ≠ 2) :
    (1 - 4 * (2⁻¹ : ℂ) ^ (a + b)) ≠ 0 := by sorry
