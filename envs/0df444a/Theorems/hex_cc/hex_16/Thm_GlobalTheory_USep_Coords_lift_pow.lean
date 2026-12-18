-- Prove2me | Theorems.hex_cc.hex_16.Thm_GlobalTheory_USep_Coords_lift_pow
-- name    : GlobalTheory.USep.Coords.lift_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:25:09.948699+00:00
-- url     : https://prove2.me/theorems/cc168628-df85-5f0f-9771-1572ddd6d37b
-- title:
--   Coords: lift pow
-- statement:
--   The Coords construction uses the lift pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionCoordinatesScalarMulSubfieldValued.lean#L44-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionCoordinatesScalarMulSubfieldValued.lean#L44-L112

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Definitions.hex_c6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordinatesScalarMulSubfieldValued
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_0e.hex_e6.Thm_GlobalTheory_SimMult_lift_pow
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_dc.hex_3d.Thm_GlobalTheory_ZH_EvCrd_lift_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.Coords
open GlobalTheory GlobalTheory.UT.SymFrame GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank GlobalTheory.CoordSep GlobalTheory.UT.CoefBasic
open GlobalTheory.TorusExt GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ConjPt
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}

theorem GlobalTheory.USep.Coords.lift_pow {m : ℕ} {T : Over (Sp V)} {y : T ⟶ D.P.A} (hy : y ^ m ^ 2 = 1)
    (θ : ThetaGrp D.P.A D.P.L ((m : ℤ) ^ 2) T) (hθ : SymLift D.P.A D.P.L ((m : ℤ) ^ 2) (m ^ 2) y θ)
    (α : LB.Gen (LB.LinComb D.P.L (K := Fin 2) ![(snd T D.P.A).left, (snd T D.P.A ^ m).left] ![(m : ℤ) ^ 2, -1]))
    (hα : α.IsGen) {κ : LB.Gen (kapLB D (𝟙 D.P.A ^ (m ^ 2)) ((m ^ 2) ^ 2) 1)} (hκ : κ.IsGen)
    (x : T ⟶ D.P.A) (z : T.left) (J) (hJ : Good D.P.L z J) :
    ((tval θ (lift (𝟙 T) x).left z J * val α (lift (𝟙 T) (y * x)).left z J) ^ (m ^ 2) ^ 2 *
      val κ (y ^ m * x ^ m).left z J) ^ m ^ 2 =
      (val α (lift (𝟙 T) x).left z J ^ (m ^ 2) ^ 2 * val κ (x ^ m).left z J) ^ m ^ 2 := by sorry
