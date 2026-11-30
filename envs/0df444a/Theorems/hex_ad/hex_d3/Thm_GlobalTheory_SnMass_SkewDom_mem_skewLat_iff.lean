-- Prove2me | Theorems.hex_ad.hex_d3.Thm_GlobalTheory_SnMass_SkewDom_mem_skewLat_iff
-- name    : GlobalTheory.SnMass.SkewDom.mem_skewLat_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:01:06.770347+00:00
-- url     : https://prove2.me/theorems/add35a66-f927-5283-9300-fefc745d2923
-- title:
--   Skew Dom: mem skew Lat iff
-- statement:
--   The Skew Dom construction uses the mem skew Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ScaledSkewLatticeFundamentalDomainOfImaginaryPar.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ScaledSkewLatticeFundamentalDomainOfImaginaryPar.lean#L21-L43

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_9d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledSkewLatticeFundamentalDomainOfImaginaryPar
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
open scoped Pointwise
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.SkewDom

theorem GlobalTheory.SnMass.SkewDom.mem_skewLat_iff {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) {I : FractionalIdeal (𝓞 E)⁰ E} (hI : ∀ x ∈ I, σ x ∈ I)
    {θ : 𝓞 E} (hθ : (θ : E) + σ θ = 1) (c : ℝ) (z : InfinitePlace E → ℝ) :
    z ∈ (skewLat (σ : E →+* E) I c : Set (InfinitePlace E → ℝ)) ↔
      ∃ b ∈ {b | ∃ x ∈ I, imV x = b}, z = (2 * c) • b := by sorry
