-- Prove2me | Theorems.hex_78.hex_22.Thm_GlobalTheory_ShiftUnitPart_prod_famB
-- name    : GlobalTheory.ShiftUnitPart.prod_famB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:12:37.511573+00:00
-- url     : https://prove2.me/theorems/7822971a-35e4-5a99-bdeb-0312282cac1b
-- title:
--   Shift Unit Part: prod fam B
-- statement:
--   The Shift Unit Part construction uses the prod fam B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsShiftedSectionDivMonomialOverChart.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsShiftedSectionDivMonomialOverChart.lean#L63-L74

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentFormsSymmOfIsUnitTauOnToricChartStatement
import Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShiftedSectionDivMonomialOverChart
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_FamPull_prod_famB
import Theorems.hex_f7.hex_89.Thm_GlobalTheory_PsiCompare_prod_famB
import Theorems.hex_64.hex_38.Thm_GlobalTheory_TorsionTranslate_prod_famB
import Theorems.hex_03.hex_00.Thm_GlobalTheory_UT_ProdConv_prod_famB
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_UU_BoxSec_prod_famB
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShiftUnitPart
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] (Q : DegPre R)

theorem GlobalTheory.ShiftUnitPart.prod_famB (ρ : Q.P.A ⟶ Q.P.A) (α : Q.X) (k : ℕ) {U : Type} [CommGroup U] (h : (Q.P.A.left ⟶ Q.P.A.left) → U) :
    ∏ i, h (ρ.left ≫ Q.famφB α i) ^ DegPre.famε k i =
      h ρ.left ^ ((k : ℤ) - 1) * h (ρ * cP Q _ α).left * (h (cP Q _ α).left)⁻¹ * h (1 : Q.P.A ⟶ Q.P.A).left := by sorry
