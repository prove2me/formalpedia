-- Prove2me | Theorems.hex_82.hex_92.Thm_GlobalTheory_QhtUnip_HeightBound_htInf_le_bd
-- name    : GlobalTheory.QhtUnip.HeightBound.htInf_le_bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:03.763256+00:00
-- url     : https://prove2.me/theorems/82920341-cd63-5e2f-a27b-05317356164d
-- title:
--   Height Bound: ht Inf le bd
-- statement:
--   The Height Bound construction uses the ht Inf le bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L78-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L78-L96

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.HeightBound
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}

theorem GlobalTheory.QhtUnip.HeightBound.htInf_le_bd {S : Finset (Pl F)} {c : ℝ≥0} (g : GL (Fin n) (AE F E))
    (hg : ∀ i j, (g : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c)
    (hg' : ∀ i j, ((g⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c)
    (w : InfinitePlace F) :
    htInf F w (Formalism.UG.bc (compInf F E w) g) ≤
      max 1 (Real.toNNReal (Real.sqrt (∑ _i : Fin n, ∑ _j : Fin n, (c : ℝ) ^ 2))) := by sorry
