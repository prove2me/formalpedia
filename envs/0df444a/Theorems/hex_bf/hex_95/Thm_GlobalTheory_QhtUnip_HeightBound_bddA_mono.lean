-- Prove2me | Theorems.hex_bf.hex_95.Thm_GlobalTheory_QhtUnip_HeightBound_bddA_mono
-- name    : GlobalTheory.QhtUnip.HeightBound.bddA_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:09.789508+00:00
-- url     : https://prove2.me/theorems/bf95b98f-0aab-58d5-80f8-e8f51fcf5be0
-- title:
--   Height Bound: bdd A mono
-- statement:
--   The Height Bound construction uses the bdd A mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L26-L35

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

theorem GlobalTheory.QhtUnip.HeightBound.bddA_mono {S S' : Finset (Pl F)} {c c' : ℝ≥0} (hS : S ⊆ S') (hc : c ≤ c') (h1 : 1 ≤ c') {z : AE F E}
    (hz : z ∈ bddA E S c) : z ∈ bddA E S' c' := by sorry
