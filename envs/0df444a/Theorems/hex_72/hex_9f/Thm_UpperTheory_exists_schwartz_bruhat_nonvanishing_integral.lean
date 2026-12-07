-- Prove2me | Theorems.hex_72.hex_9f.Thm_UpperTheory_exists_schwartz_bruhat_nonvanishing_integral
-- name    : UpperTheory.exists_schwartz_bruhat_nonvanishing_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:22.70868+00:00
-- url     : https://prove2.me/theorems/729f772b-a4b4-55ce-961c-bc10847de491
-- title:
--   Upper Theory: exists schwartz bruhat nonvanishing integral
-- statement:
--   The Upper Theory construction uses the exists schwartz bruhat nonvanishing integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSchwartzBruhatNonvanishingIntegral.lean#L54-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSchwartzBruhatNonvanishingIntegral.lean#L54-L151

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_a4.hex_ed.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSchwartzBruhatPreserved
import Definitions.hex_66.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarIntegralUnitsScaling
import Definitions.hex_f1.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteUnitContractions
import Definitions.hex_4c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAbsPowerLocallyConstant
import Definitions.hex_6e.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSchwartzBruhatNonvanishingIntegral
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

theorem UpperTheory.exists_schwartz_bruhat_nonvanishing_integral :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (ψ : AddChar (Fv F v) ℂ), Continuous ψ → ψ ≠ 1 →
        ∀ [MeasurableSpace (Fv F v ⊗[F] E)] [BorelSpace (Fv F v ⊗[F] E)] (m : Measure (Fv F v ⊗[F] E)) [m.IsAddHaarMeasure],
        ∀ (μ : Measure (idelesAt E (evFin F v))), IsNormE E v μ → ∀ (ν : Chr F E), Continuous ν → ∀ z : ℕ, 2 ≤ z →
        ∃ T ∈ SB (Fv F v ⊗[F] E), ∃ C : Set (idelesAt E (evFin F v)), IsCompact C ∧
          (∀ t, four v ψ m T t ≠ 0 → ∃ l ∈ C, compFin F E v (l.1 : AE F E) = t) ∧
          (∫ l : idelesAt E (evFin F v), T (compFin F E v (l.1 : AE F E)) * (ν l.1 : ℂ) * ((absE F E l.1 : ℝ) : ℂ) ^ z ∂μ) ≠ 0 := by sorry
