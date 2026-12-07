-- Prove2me | Theorems.hex_cd.hex_a6.Thm_UpperTheory_haar_integral_units_scaling
-- name    : UpperTheory.haar_integral_units_scaling
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:40.995624+00:00
-- url     : https://prove2.me/theorems/cda6e275-6699-5971-98db-2f869e576cf9
-- title:
--   Upper Theory: haar integral units scaling
-- statement:
--   The Upper Theory construction uses the haar integral units scaling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HaarIntegralUnitsScaling.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HaarIntegralUnitsScaling.lean#L25-L36

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_66.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarIntegralUnitsScaling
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny

theorem UpperTheory.haar_integral_units_scaling :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F), ∀ [MeasurableSpace (Fv F v ⊗[F] E)] [BorelSpace (Fv F v ⊗[F] E)] (m : Measure (Fv F v ⊗[F] E)) [m.IsAddHaarMeasure],
        ∀ (u : (Fv F v ⊗[F] E)ˣ) (f : Fv F v ⊗[F] E → ℂ),
          ∫ s, f ((u : Fv F v ⊗[F] E) * s) ∂m = (((GlobalTheory.Doubling.absEv F E v u : ℝ) : ℂ))⁻¹ * ∫ s, f s ∂m := by sorry
