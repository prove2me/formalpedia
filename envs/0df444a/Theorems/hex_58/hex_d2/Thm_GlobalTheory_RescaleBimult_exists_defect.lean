-- Prove2me | Theorems.hex_58.hex_d2.Thm_GlobalTheory_RescaleBimult_exists_defect
-- name    : GlobalTheory.RescaleBimult.exists_defect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:58:22.520028+00:00
-- url     : https://prove2.me/theorems/58d2cf0d-d49f-52fc-b418-5625136a52dd
-- title:
--   Rescale Bimult: exists defect
-- statement:
--   The Rescale Bimult construction uses the exists defect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationRescaleTauBimultExists.lean#L43-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationRescaleTauBimultExists.lean#L43-L83

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_7b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleTrivialization
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleTauBimultExists
import Theorems.hex_94.hex_e3.Thm_GlobalTheory_CubeLift_exists_defect
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_57.hex_86.Thm_GlobalTheory_LabelsAgree_exists_defect
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_PsiInt_exists_defect
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_b1.hex_0b.Thm_GlobalTheory_UU_BiLift_exists_defect
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.RescaleBimult
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.RescaleBimult.exists_defect (D : DegPre R) (a a' b : D.X) : ∃ k : (FractionRing R)ˣ, ∀ (z : (TK R).left) J, Good D.P.L z J →
    val (D.psi (a + a' + b)) (𝟙 _) z J * val (D.psi a) (𝟙 _) z J * val (D.psi a') (𝟙 _) z J * val (D.psi b) (𝟙 _) z J *
      val D.rigK (𝟙 _) z J *
      cubV D.cub z J (toUnit (TK R) ≫ D.c a) (toUnit (TK R) ≫ D.c a') (toUnit (TK R) ≫ D.c b) =
      gm (𝟙 (TK R).left) z ⊤ (unitOn k) *
        (val (D.psi (a + a')) (𝟙 _) z J * val (D.psi (a + b)) (𝟙 _) z J * val (D.psi (a' + b)) (𝟙 _) z J) := by sorry
