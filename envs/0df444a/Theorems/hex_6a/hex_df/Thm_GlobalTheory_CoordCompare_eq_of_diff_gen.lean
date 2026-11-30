-- Prove2me | Theorems.hex_6a.hex_df.Thm_GlobalTheory_CoordCompare_eq_of_diff_gen
-- name    : GlobalTheory.CoordCompare.eq_of_diff_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:13:02.165036+00:00
-- url     : https://prove2.me/theorems/6adf6c3d-335d-5769-82f8-670ed410ba21
-- title:
--   Coord Compare: eq of diff gen
-- statement:
--   The Coord Compare construction uses the eq of diff gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UnifPreCAndCoordCorrespond.lean#L83-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UnifPreCAndCoordCorrespond.lean#L83-L113

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoordCompare

theorem GlobalTheory.CoordCompare.eq_of_diff_gen {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R']
    {A : Over (Spec (CommRingCat.of R))} [GrpObj A] [IsCommMonObj A] {L : LB A.left} (hL : L.IsLB)
    (hK : KTriv A L) (t : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    (a b : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) {Y : Over (Spec (CommRingCat.of R))} (y : Y ⟶ A)
    (n : Over.mk t ⊗ A ⟶ Y) (hn : n ≫ y = snd _ _ * (toUnit _ ≫ a)⁻¹)
    (v : LB.Gen (LB.LinComb L (diffφ y a b) ![1, -1, 1, -1])) (hv : v.IsGen) :
    t ≫ a.left = t ≫ b.left := by sorry
