-- Prove2me | Theorems.hex_ca.hex_12.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_sec_zero_of_thick_zero__2f52f77d95df
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_sec_zero_of_thick_zero__2f52f77d95df
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:27.202563+00:00
-- url     : https://prove2.me/theorems/ca12f295-2fa4-5526-8565-c88be3ebe3d2
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR sec zero of thick zero  2f52f77d95df: P2 M Reciprocity Theory Chart Restriction G DVR sec zero of thick zero  2f52f77d95df
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR sec zero of thick zero  2f52f77d95df construction uses the P2 M Reciprocity Theory Chart Restriction G DVR sec zero of thick zero  2f52f77d95df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/SecZeroOfThickZero.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/SecZeroOfThickZero.lean#L19-L31

import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
import Definitions.hex_6c.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_MemPowOfThickZero
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
import Definitions.hex_f2.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SecZeroOfThickZero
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_sec_zero_of_thick_zero__2f52f77d95df (hLB : lemmaBSt.{0}) (G : Over (Spec (CommRingCat.of V))) [GrpObj G]
    [hG : IsSemiAbelian G] (N : LB G.left) (hN : N.IsLB) (x : LB.Sec N)
    (hx : ∀ e i, ((fstG (maximalIdeal V) e G).left.app (N.U i)).hom (x.f i) = 0) : ∀ i, x.f i = 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«sec_zero_of_thick_zero'» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_sec_zero_of_thick_zero__2f52f77d95df
