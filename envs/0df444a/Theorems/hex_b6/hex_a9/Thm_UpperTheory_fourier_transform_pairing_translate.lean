-- Prove2me | Theorems.hex_b6.hex_a9.Thm_UpperTheory_fourier_transform_pairing_translate
-- name    : UpperTheory.fourier_transform_pairing_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:30.121028+00:00
-- url     : https://prove2.me/theorems/b6a9c311-bc36-5f97-ae70-4a419f19e648
-- title:
--   Upper Theory: fourier transform pairing translate
-- statement:
--   The Upper Theory construction uses the fourier transform pairing translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierTransformPairingTranslate.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierTransformPairingTranslate.lean#L50-L67

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_a4.hex_ed.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSchwartzBruhatPreserved
import Definitions.hex_66.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarIntegralUnitsScaling
import Definitions.hex_b3.hex_91.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierTransformPairingTranslate
import Theorems.hex_10.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_four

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

theorem UpperTheory.fourier_transform_pairing_translate :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (ψ : AddChar (Fv F v) ℂ), Continuous ψ → ψ ≠ 1 →
        ∀ [MeasurableSpace (Fv F v ⊗[F] E)] [BorelSpace (Fv F v ⊗[F] E)] (m : Measure (Fv F v ⊗[F] E)) [m.IsAddHaarMeasure], ∀ T₁ ∈ SB (Fv F v ⊗[F] E), ∀ T₂ ∈ SB (Fv F v ⊗[F] E), ∀ y : (Fv F v ⊗[F] E)ˣ,
          ∫ x, four v ψ m T₂ x * T₁ (x * (y : Fv F v ⊗[F] E)) ∂m = ∫ x, four v ψ m T₁ x * T₂ (x * (y : Fv F v ⊗[F] E)) ∂m := by sorry
