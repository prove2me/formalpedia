-- Prove2me | Theorems.hex_d5.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_indepToC_comp
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.indepToC_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:08:22.961044+00:00
-- url     : https://prove2.me/theorems/d52313cd-116c-5c27-8372-94a6d7611354
-- title:
--   Pullback Sections: indep To C comp
-- statement:
--   The Pullback Sections construction uses the indep To C comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SpanInst.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/SpanInst.lean#L10-L14

import Definitions.hex_a9.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanSteps
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_cf.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanInst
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.indepToC_comp {K : Type*} [Field K] {σ : K →+* ℂ} {C C' : Type*} [AddCommGroup C] [Module K C]
    [AddCommGroup C'] [Module K C'] {W : Type*} [AddCommGroup W] [Module ℂ W] (J : C →ₛₗ[σ] W)
    (hJ : IndepToC J) (ι : C' →ₗ[K] C) (hι : Function.Injective ι) : IndepToC (J.comp ι) := by sorry
