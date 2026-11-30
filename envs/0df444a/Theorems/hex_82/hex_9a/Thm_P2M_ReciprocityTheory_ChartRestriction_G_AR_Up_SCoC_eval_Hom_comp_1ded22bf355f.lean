-- Prove2me | Theorems.hex_82.hex_9a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoC_eval_Hom_comp_1ded22bf355f
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoC_eval_Hom_comp_1ded22bf355f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:54:56.935267+00:00
-- url     : https://prove2.me/theorems/829aa3c8-20b4-5b51-8a9b-b3be65ba9a89
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up SCo C eval Hom comp 1ded22bf355f: P2 M Reciprocity Theory Chart Restriction G AR Up SCo C eval Hom comp 1ded22bf355f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up SCo C eval Hom comp 1ded22bf355f construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up SCo C eval Hom comp 1ded22bf355f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfC.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfC.lean#L12-L16

import Definitions.hex_60.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfA
import Definitions.hex_f2.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
noncomputable section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ιB : Type} [Fintype ιB]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoC_eval_Hom_comp_1ded22bf355f (φ : Ω →+* ℂ) (y : ιB → Ω) :
    eval₂Hom (φ.comp (algebraMap K Ω)) (φ ∘ y) = φ.comp (aeval y : MvPolynomial ιB K →ₐ[K] Ω).toRingHom := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«SCoC».«eval₂Hom_comp» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoC_eval_Hom_comp_1ded22bf355f
