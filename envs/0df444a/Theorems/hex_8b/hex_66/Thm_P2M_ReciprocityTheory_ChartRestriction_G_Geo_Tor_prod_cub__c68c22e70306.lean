-- Prove2me | Theorems.hex_8b.hex_66.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub__c68c22e70306
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub__c68c22e70306
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:22:47.894497+00:00
-- url     : https://prove2.me/theorems/8b66acfb-717f-5798-9192-7fb08480fab2
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Geo Tor prod cub  c68c22e70306: P2 M Reciprocity Theory Chart Restriction G Geo Tor prod cub  c68c22e70306
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Geo Tor prod cub  c68c22e70306 construction uses the P2 M Reciprocity Theory Chart Restriction G Geo Tor prod cub  c68c22e70306 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean#L58-L60

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) {T T' : Over S}
attribute [local semireducible] cubG cubφ cubε

theorem P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub__c68c22e70306 (x x' y : T ⟶ A) {U : Type} [CommGroup U] (h : (T.left ⟶ A.left) → U) :
    ∏ I, h (cubφ x x' y I) ^ cubε I = h (x * x' * y).left * (h (x * x').left)⁻¹ * (h (x * y).left)⁻¹ * (h (x' * y).left)⁻¹ *
      h x.left * h x'.left * h y.left * (h (1 : T ⟶ A).left)⁻¹ := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Geo».«Tor».«prod_cubφ» := P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub__c68c22e70306
