-- Prove2me | Theorems.hex_a2.hex_a0.Thm_GlobalTheory_SumDeg_val_psi
-- name    : GlobalTheory.SumDeg.val_psi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:33:32.56964+00:00
-- url     : https://prove2.me/theorems/a2a047bf-523c-5886-9f57-b1b1325595a8
-- title:
--   Sum Deg: val psi
-- statement:
--   The Sum Deg construction uses the val psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductDegenerationDataSum.lean#L415-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductDegenerationDataSum.lean#L415-L422

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_f2.hex_63.Thm_GlobalTheory_ConstFam_val_psi
import Theorems.hex_bd.hex_b7.Thm_GlobalTheory_Ex_UnitVal_val_psi
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_d4.hex_ae.Thm_GlobalTheory_PsiBaseChange_val_psi
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumProd
open GlobalTheory GlobalTheory.SumDeg
variable {R : Type} [CommRing R] [IsDomain R] (D₁ D₂ : DegPre R) (P : PolAV (Spec (CommRingCat.of R)))
  (a₁ : P.A ⟶ D₁.P.A) (a₂ : P.A ⟶ D₂.P.A) [IsMonHom a₁] [IsMonHom a₂]
variable [IsIso (lift a₁ a₂)]
variable (h : P.L = sL D₁ D₂ P a₁ a₂)

theorem GlobalTheory.SumDeg.val_psi (x : D₁.X × D₂.X) {y : (TK R).left} {J} (hJ : Good (sL D₁ D₂ P a₁ a₂) y J)
    {J₁} (hJ₁ : Good D₁.P.L y J₁) {J₂} (hJ₂ : Good D₂.P.L y J₂) :
    val ((sumPre D₁ D₂ P a₁ a₂ h).psi x) (𝟙 _) y J =
      (chg₂ D₁.P.L D₂.P.L a₁.left a₂.left y J J₁ J₂ (ptK (sC D₁ D₂ P a₁ a₂ x)))⁻¹ *
        (val (D₁.psi x.1) (𝟙 _) y J₁ * val (D₂.psi x.2) (𝟙 _) y J₂) := by sorry
