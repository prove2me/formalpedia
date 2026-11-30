-- Prove2me | Theorems.hex_c1.hex_af.Thm_GlobalTheory_LeviIso_measurePreserving_withDensity_of_invariant
-- name    : GlobalTheory.LeviIso.measurePreserving_withDensity_of_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:34:47.660731+00:00
-- url     : https://prove2.me/theorems/c1af5f83-6da4-5fb9-9ed4-65d9f31c9ec9
-- title:
--   Levi Iso: measure Preserving with Density of invariant
-- statement:
--   The Levi Iso construction uses the measure Preserving with Density of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarComplexGLMatricesConjAndSingularNull.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarComplexGLMatricesConjAndSingularNull.lean#L18-L27

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso

theorem GlobalTheory.LeviIso.measurePreserving_withDensity_of_invariant {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : MeasurePreserving f μ μ) {g : X → ENNReal} (hg : Measurable g) (hfg : ∀ x, g (f x) = g x) :
    MeasurePreserving f (μ.withDensity g) (μ.withDensity g) := by sorry
