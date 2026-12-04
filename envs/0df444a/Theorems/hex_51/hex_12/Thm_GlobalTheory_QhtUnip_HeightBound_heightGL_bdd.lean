-- Prove2me | Theorems.hex_51.hex_12.Thm_GlobalTheory_QhtUnip_HeightBound_heightGL_bdd
-- name    : GlobalTheory.QhtUnip.HeightBound.heightGL_bdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:03.878482+00:00
-- url     : https://prove2.me/theorems/5112ae57-fceb-5463-84c8-84123fb8399e
-- title:
--   Height Bound: height GL bdd
-- statement:
--   The Height Bound construction uses the height GL bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L98-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L98-L118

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

theorem GlobalTheory.QhtUnip.HeightBound.heightGL_bdd : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (ι : Type) (g : ι → GL (Fin n) (AE F E)),
    (∀ i j, (fun t => (g t : Matrix (Fin n) (Fin n) (AE F E)) i j) ∈ Bdd F E ι) →
    (∀ i j, (fun t => (((g t)⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j) ∈ Bdd F E ι) →
    ∃ K : ℝ≥0, ∀ t, heightGL F (g t) ≤ K := by sorry
