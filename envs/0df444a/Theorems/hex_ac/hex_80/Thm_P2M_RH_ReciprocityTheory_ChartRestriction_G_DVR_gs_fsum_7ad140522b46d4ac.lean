-- Prove2me | Theorems.hex_ac.hex_80.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum_7ad140522b46d4ac
-- name    : P2M_RH_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum_7ad140522b46d4ac
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:01:17.960616+00:00
-- url     : https://prove2.me/theorems/ac80b0e1-d507-57c7-9926-a4ffb993caa7
-- title:
--   P2 M RH Reciprocity Theory Chart Restriction G DVR gs fsum 7ad140522b46d4ac: P2 M RH Reciprocity Theory Chart Restriction G DVR gs fsum 7ad140522b46d4ac
-- statement:
--   The P2 M RH Reciprocity Theory Chart Restriction G DVR gs fsum 7ad140522b46d4ac construction uses the P2 M RH Reciprocity Theory Chart Restriction G DVR gs fsum 7ad140522b46d4ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/NuExtPf.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/NuExtPf.lean#L29-L31

import Definitions.hex_66.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtSt
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_4d.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing QForm

theorem P2M_RH_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum_7ad140522b46d4ac {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) {κ : Type} (S : Finset κ)
    (a : κ → Γ(X, U)) : gs f y U (∑ i ∈ S, a i) = ∑ i ∈ S, gs f y U (a i) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«gs_fsum» := P2M_RH_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum_7ad140522b46d4ac
