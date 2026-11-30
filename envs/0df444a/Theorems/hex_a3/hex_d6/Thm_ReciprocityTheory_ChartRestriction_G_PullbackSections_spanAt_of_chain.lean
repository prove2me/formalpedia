-- Prove2me | Theorems.hex_a3.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_spanAt_of_chain
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.spanAt_of_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:07:45.829837+00:00
-- url     : https://prove2.me/theorems/a3d6f207-dc90-5e44-989c-382e2073d42c
-- title:
--   Pullback Sections: span At of chain
-- statement:
--   The Pullback Sections construction uses the span At of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SpanGlue.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SpanGlue.lean#L76-L89

import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_ef.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.spanAt_of_chain {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
    (ka : WeightFamilies.Wt D j) {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : B.KO →+* ℂ}
    (J : B.Cusp j ka →ₛₗ[σ] W) (hJ : IndepToC J) (Sp : Submodule ℂ W) (A : Set W)
    (hmem : ∀ f, J f ∈ Sp) (hsp : Sp ≤ Submodule.span ℂ A)
    (hA : A ⊆ Submodule.span ℂ (J '' ((X.shortTh ka : Submodule (𝓞 B.KO) (B.Cusp j ka)) : Set (B.Cusp j ka)))) :
    SpanAt X ka := by sorry
