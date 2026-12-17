-- Prove2me | Theorems.hex_79.hex_54.Thm_GlobalTheory_PolFan_FullCone_exists_cone_span_balanced
-- name    : GlobalTheory.PolFan.FullCone.exists_cone_span_balanced
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:14:17.114837+00:00
-- url     : https://prove2.me/theorems/7954e648-bd43-59e1-ad6a-f0a2c21e0618
-- title:
--   Full Cone: exists cone span balanced
-- statement:
--   The Full Cone construction uses the exists cone span balanced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BalancedFormConeRefinement.lean#L15-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BalancedFormConeRefinement.lean#L15-L64

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralSupportFunctionStatement
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIncreaseOfNonSpanStatement
import Definitions.hex_ef.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformBoundSupportFunctionsStatement
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormConeRefinement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.FullCone

theorem GlobalTheory.PolFan.FullCone.exists_cone_span_balanced : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q g : ℕ) (φs : InvFun ℤ) (𝒩 : Finset ℕ) (φ : InvFun (𝓞 E)) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X] (k : ℕ) (γ : Fin k → LinearMap.BilinForm ℤ X), Module.finrank ℚ E * q ≤ g → IsPolFan id g φs → Refines H q φs 𝒩 φ → Module.finrank (𝓞 E) X ≤ q → ConeZ E φs X k γ → ∀ be ∈ balForms H.bar X, (∀ y, 0 ≤ be y y) → GlobalTheory.ChartMono.InRealCone γ be → ∃ (k₁ : ℕ) (δ : Fin k₁ → LinearMap.BilinForm ℤ X), IsCone H.bar φ δ ∧ GlobalTheory.ChartMono.InRealCone δ be ∧ ∀ β ∈ balForms H.bar X, GlobalTheory.ChartMono.InRealCone γ β → ∃ (M : ℕ) (a : Fin k₁ → ℤ), 0 < M ∧ (M : ℤ) • β = ∑ i, a i • δ i := by sorry
