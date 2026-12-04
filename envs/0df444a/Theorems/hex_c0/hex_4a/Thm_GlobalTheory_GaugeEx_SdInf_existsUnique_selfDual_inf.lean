-- Prove2me | Theorems.hex_c0.hex_4a.Thm_GlobalTheory_GaugeEx_SdInf_existsUnique_selfDual_inf
-- name    : GlobalTheory.GaugeEx.SdInf.existsUnique_selfDual_inf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:08.542018+00:00
-- url     : https://prove2.me/theorems/c04a22e0-63ac-5155-ae2c-d7394848f9f3
-- title:
--   Sd Inf: exists Unique self Dual inf
-- statement:
--   The Sd Inf construction uses the exists Unique self Dual inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueSelfDualHaarMeasureInfiniteAdeles.lean#L188-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueSelfDualHaarMeasureInfiniteAdeles.lean#L188-L229

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_f9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacterStatement
import Definitions.hex_91.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmForm
import Definitions.hex_2e.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsUniqueNormed
import Definitions.hex_d2.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralCompContinuousLinearEquiv
import Definitions.hex_07.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.SdInf

theorem GlobalTheory.GaugeEx.SdInf.existsUnique_selfDual_inf : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → (∃! ν, SdR (Ainf F) (psiInf F ψ) ν) ∧ ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∃! μ, SdW F E σ M J (Ainf F) (psiInf F ψ) 1 μ := by sorry
