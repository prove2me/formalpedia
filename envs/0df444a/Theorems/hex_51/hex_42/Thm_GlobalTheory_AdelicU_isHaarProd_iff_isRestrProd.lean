-- Prove2me | Theorems.hex_51.hex_42.Thm_GlobalTheory_AdelicU_isHaarProd_iff_isRestrProd
-- name    : GlobalTheory.AdelicU.isHaarProd_iff_isRestrProd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:09.345248+00:00
-- url     : https://prove2.me/theorems/514279b4-f0fd-5cd3-9235-27ddacfd83ee
-- title:
--   Adelic U: is Haar Prod iff is Restr Prod
-- statement:
--   The Adelic U construction uses the is Haar Prod iff is Restr Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsRestrictedProdFinAwayIffIsProdMeasureFinAway.lean#L115-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsRestrictedProdFinAwayIffIsProdMeasureFinAway.lean#L115-L125

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct ENNReal NNReal
open NumberField IsDedekindDomain MeasureTheory MeasureTheory.Measure Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.RestrMeas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
omit [NumberField E]
variable {σ J L} {S : Finset (HeightOneSpectrum (𝓞 F))} {μa : ∀ w, Measure (GArch σ J w)}
  {μf : ∀ v, Measure (GLoc σ J v)} {νf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)}

theorem GlobalTheory.AdelicU.isHaarProd_iff_isRestrProd {X W V : Type} {Ya : W → Type} {Yf : V → Type} [Group X] [∀ w, Group (Ya w)]
    [∀ v, Group (Yf v)] [TopologicalSpace X] [∀ w, TopologicalSpace (Ya w)] [∀ v, TopologicalSpace (Yf v)] [Fintype W]
    [MeasurableSpace X] [∀ w, MeasurableSpace (Ya w)] [∀ v, MeasurableSpace (Yf v)] {pa : ∀ w, X →* Ya w}
    {pf : ∀ v, X →* Yf v} {K : ∀ v, Subgroup (Yf v)} {μa : ∀ w, Measure (Ya w)} {μf : ∀ v, Measure (Yf v)}
    {μ : Measure X} : IsHaarProd pa pf K μa μf μ ↔ IsRestrProd pa pf K μa μf μ := by sorry
