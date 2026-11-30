-- Prove2me | Theorems.hex_99.hex_79.Thm_GlobalTheory_UnitriSection_hf_sum_l
-- name    : GlobalTheory.UnitriSection.hf_sum_l
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:14:15.322733+00:00
-- url     : https://prove2.me/theorems/99797668-155f-4d7f-ac63-aa4f6632eb89
-- title:
--   Unitri Section: hf sum l
-- statement:
--   The Unitri Section construction uses the hf sum l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean#L33-L38

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)

theorem GlobalTheory.UnitriSection.hf_sum_l {ι : Type} (t : Finset ι) (c : ι → A) (x : ι → Fin n → A) (z : Fin n → A) :
    Formalism.UG.hform s J (∑ i ∈ t, c i • x i) z = ∑ i ∈ t, s (c i) * Formalism.UG.hform s J (x i) z := by sorry
