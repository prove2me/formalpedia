-- Prove2me | Theorems.hex_80.hex_dd.Thm_GlobalTheory_QhtUnip_HeightBound_exists_common
-- name    : GlobalTheory.QhtUnip.HeightBound.exists_common
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:04:58.87148+00:00
-- url     : https://prove2.me/theorems/80dd323a-4e42-5ac1-aef2-dff576c30ff9
-- title:
--   Height Bound: exists common
-- statement:
--   The Height Bound construction uses the exists common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L37-L44

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.QhtUnip.HeightBound.exists_common {κ ι : Type} [Fintype κ] (f : κ → ι → AE F E) (hf : ∀ k, f k ∈ Bdd F E ι) :
    ∃ (S : Finset (Pl F)) (c : ℝ≥0), 1 ≤ c ∧ ∀ k t, f k t ∈ bddA E S c := by sorry
