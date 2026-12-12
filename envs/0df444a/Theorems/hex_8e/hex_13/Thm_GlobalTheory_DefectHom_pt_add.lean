-- Prove2me | Theorems.hex_8e.hex_13.Thm_GlobalTheory_DefectHom_pt_add
-- name    : GlobalTheory.DefectHom.pt_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:57:20.663922+00:00
-- url     : https://prove2.me/theorems/8e13905d-2dfd-5dd9-9eb2-f4848d95b882
-- title:
--   Defect Hom: pt add
-- statement:
--   The Defect Hom construction uses the pt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomEvenDefectBimultiplicativePeriods.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomEvenDefectBimultiplicativePeriods.lean#L33-L35

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_a2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetrySecondDifferenceEqCubicalRatioStatement
import Definitions.hex_44.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauPeriodValNegCubicalRatioStatement
import Definitions.hex_12.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomEvenDefectBimultiplicativePeriods
import Theorems.hex_fd.hex_bb.Thm_GlobalTheory_CompRat_Acts_pt_add
import Theorems.hex_bf.hex_65.Thm_GlobalTheory_TanMod_TanSp_pt_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.DefectHom
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.DefectHom.pt_add (D : DegPre R) (a b : D.X) :
    toUnit (TK R) ≫ D.c (a + b) = (toUnit (TK R) ≫ D.c a) * (toUnit (TK R) ≫ D.c b) := by sorry
