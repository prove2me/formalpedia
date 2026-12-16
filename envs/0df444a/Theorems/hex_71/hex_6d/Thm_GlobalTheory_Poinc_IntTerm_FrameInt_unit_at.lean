-- Prove2me | Theorems.hex_71.hex_6d.Thm_GlobalTheory_Poinc_IntTerm_FrameInt_unit_at
-- name    : GlobalTheory.Poinc.IntTerm.FrameInt.unit_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:06:30.052318+00:00
-- url     : https://prove2.me/theorems/716dddde-110e-5ff8-a5a9-575c7ebe3238
-- title:
--   Frame Int: unit at
-- statement:
--   The Frame Int construction uses the unit at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFrameEqConstMulIntegralGenerator.lean#L61-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFrameEqConstMulIntegralGenerator.lean#L61-L86

import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
import Definitions.hex_58.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenMulPullPowUnif
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_fe.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedMulIsoUniformisationGenericFibreOneConStatement
import Definitions.hex_c7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedFrameRatioIntegralFrameChartIndependeStatement
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFrameEqConstMulIntegralGenerator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.IntTerm GlobalTheory.Poinc.IntTerm.FrameInt
open GlobalTheory.UT.CoefBasic GlobalTheory.Poinc.Sep.Frames
variable {V : Type} [CommRing V] [IsDomain V]

theorem GlobalTheory.Poinc.IntTerm.FrameInt.unit_at (G : Over (Sp V)) [GrpObj G] (M : RigLB G) (N : ℕ)
    (β : LB.Gen (LB.LinComb M.L (K := Fin 2) ![𝟙 G.left, (mulA G N).left] ![(N : ℤ) ^ 2, -1])) (hβ : β.IsGen)
    (h : 𝟙_ (Over (Sp V)) ⟶ G) (hN : h ^ N = 1)
    (f₀ : LB.Gen (LB.LinComb M.L (K := Fin 1) (fun _ => h.left) (fun _ => 1))) (hf₀ : f₀.IsGen) :
    ∃ u : Vˣ, ∀ z J, Good M.L z J →
      (val β ((toUnit (TF (R := V) (FractionRing V))).left ≫ h.left) z J *
          val M.rig (toUnit (TF (R := V) (FractionRing V))).left z J).val =
        UT.cst (FractionRing V) z (algebraMap V (FractionRing V) u) *
          (val f₀ (toUnit (TF (R := V) (FractionRing V))).left z J ^ (N ^ 2)).val := by sorry
