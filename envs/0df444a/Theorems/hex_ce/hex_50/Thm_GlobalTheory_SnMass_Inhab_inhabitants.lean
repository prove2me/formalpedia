-- Prove2me | Theorems.hex_ce.hex_50.Thm_GlobalTheory_SnMass_Inhab_inhabitants
-- name    : GlobalTheory.SnMass.Inhab.inhabitants
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:58:30.3927+00:00
-- url     : https://prove2.me/theorems/ce507d2e-9f48-5431-b5e3-1bbe24200b86
-- title:
--   Inhab: inhabitants
-- statement:
--   The Inhab construction uses the inhabitants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPlacesEqTrace.lean#L484-L503
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPlacesEqTrace.lean#L484-L503

import Mathlib
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasure
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants GlobalTheory.SgAlg GlobalTheory.SgGlob
open Formalism.MainNotions.S (IsHaarOn)
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Inhab

theorem GlobalTheory.SnMass.Inhab.inhabitants :
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
      IsCMExt F E σ → Algebra.FormallyUnramified (𝓞 F) (𝓞 E) →
      ∀ (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E)
        (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E))
        (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
        (μw : InfinitePlace E → Measure (Mt k r)),
        IsHermND σ J → GlobalTheory.SgGlob.SelfDual (σ : E →+* E) J Λ → IsModelAt J A →
        (∀ w, IsHaarOn (UH (Hpk k r)) (μw w)) → ∃ V₀, V₀ ≠ 0 ∧ V₀ ≠ ⊤ ∧ GlobData σ J Λ A μw V₀) ∧
    (∃ (_ : IsCMField (CyclotomicField 21 ℚ)), ∀ k r : ℕ, ∃ (μ : Measure (Mt k r)) (V₀ : ℝ≥0∞), V₀ ≠ 0 ∧ V₀ ≠ ⊤ ∧
      GlobData (F := maximalRealSubfield (CyclotomicField 21 ℚ))
        (IsCMField.complexConj (CyclotomicField 21 ℚ) : CyclotomicField 21 ℚ →ₐ[_] CyclotomicField 21 ℚ)
        (hStd (CyclotomicField 21 ℚ) k r) (intLat _ _) (fun _ => 1) (fun _ => μ) V₀) ∧
    ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∃ ψ, IsStdChar F ψ := by sorry
