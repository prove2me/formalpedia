-- Prove2me | Theorems.hex_77.hex_0f.Thm_GlobalTheory_SnMass_SkewVol_mixedSpace_reIm_coords
-- name    : GlobalTheory.SnMass.SkewVol.mixedSpace_reIm_coords
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:04:20.272302+00:00
-- url     : https://prove2.me/theorems/770f80fc-269b-5241-b0dd-73674b3ab9be
-- title:
--   Skew Vol: mixed Space re Im coords
-- statement:
--   The Skew Vol construction uses the mixed Space re Im coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMixedSpaceReImCoordsTotallyComplex.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMixedSpaceReImCoordsTotallyComplex.lean#L65-L72

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_ff.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMixedSpaceReImCoordsTotallyComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.SkewVol
open NumberField.InfinitePlace

theorem GlobalTheory.SnMass.SkewVol.mixedSpace_reIm_coords : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E →
    ∃ e : mixedEmbedding.mixedSpace E ≃L[ℝ] ((InfinitePlace E → ℝ) × (InfinitePlace E → ℝ)),
      MeasurePreserving e volume volume ∧ ∀ x : E, e (mixedEmbedding E x) = (reV x, imV x) := by sorry
