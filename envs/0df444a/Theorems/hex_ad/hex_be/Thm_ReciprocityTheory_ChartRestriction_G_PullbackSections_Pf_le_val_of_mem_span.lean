-- Prove2me | Theorems.hex_ad.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_le_val_of_mem_span
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.le_val_of_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:30:18.213114+00:00
-- url     : https://prove2.me/theorems/adbe1720-7b4b-5340-91e4-6c339894c439
-- title:
--   Pf: le val of mem span
-- statement:
--   The Pf construction uses the le val of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/WeightAssemblyClause.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/WeightAssemblyClause.lean#L18-L45

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_58.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightAssemblyClause
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.le_val_of_mem_span {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R]
    [Algebra (𝓞 K) R] [IsScalarTower (𝓞 K) K R] {la : HeightOneSpectrum (𝓞 K)} {v : R → EReal} (hv : IsVal la v)
    {s : Set R} {c : EReal} (hc : ∀ g ∈ s, c ≤ v g) : ∀ g ∈ Submodule.span (𝓞 K) s, c ≤ v g := by sorry
