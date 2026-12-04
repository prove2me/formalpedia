-- Prove2me | Theorems.hex_94.hex_e2.Thm_GlobalTheory_QhtUnip_HeightBound_htFin_eq_one_bd
-- name    : GlobalTheory.QhtUnip.HeightBound.htFin_eq_one_bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:18.925852+00:00
-- url     : https://prove2.me/theorems/94e2c991-0223-5492-8efb-40be11ea4b81
-- title:
--   Height Bound: ht Fin eq one bd
-- statement:
--   The Height Bound construction uses the ht Fin eq one bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L69-L76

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

theorem GlobalTheory.QhtUnip.HeightBound.htFin_eq_one_bd {S : Finset (Pl F)} {c : ℝ≥0} (g : GL (Fin n) (AE F E))
    (hg : ∀ i j, (g : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c)
    (hg' : ∀ i j, ((g⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c) {v : Pl F}
    (hv : v ∉ S) : htFin F v (Formalism.UG.bc (compFin F E v) g) = 1 := by sorry
