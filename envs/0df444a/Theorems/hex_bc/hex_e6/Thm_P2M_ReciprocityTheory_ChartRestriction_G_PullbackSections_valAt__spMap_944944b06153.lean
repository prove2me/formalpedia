-- Prove2me | Theorems.hex_bc.hex_e6.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_valAt__spMap_944944b06153
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_valAt__spMap_944944b06153
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:48:56.668164+00:00
-- url     : https://prove2.me/theorems/bce656d6-9738-4dda-8dbc-d999cb053fcb
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections val At  sp Map 944944b06153: P2 M Reciprocity Theory Chart Restriction G Pullback Sections val At  sp Map 944944b06153
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections val At  sp Map 944944b06153 construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections val At  sp Map 944944b06153 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnLocal.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnLocal.lean#L10-L25

import Definitions.hex_bc.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairB
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_a6.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnLocal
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
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.TB.ValAt

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_valAt__spMap_944944b06153 {A : Type} [CommRing A] (ψ : A →+* ℂ) (a : A) :
    valAt' (spMap ψ) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = ψ a := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«valAt'_spMap» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_valAt__spMap_944944b06153
