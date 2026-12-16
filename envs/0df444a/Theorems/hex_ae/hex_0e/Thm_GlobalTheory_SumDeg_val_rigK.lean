-- Prove2me | Theorems.hex_ae.hex_0e.Thm_GlobalTheory_SumDeg_val_rigK
-- name    : GlobalTheory.SumDeg.val_rigK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:22:05.433384+00:00
-- url     : https://prove2.me/theorems/ae0e76c9-0d39-5c7b-bdd8-48f4bdeb1d03
-- title:
--   Sum Deg: val rig K
-- statement:
--   The Sum Deg construction uses the val rig K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductDegenerationDataSum.lean#L424-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductDegenerationDataSum.lean#L424-L433

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_5c.hex_1d.Thm_GlobalTheory_TauValues_val_rigK
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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

theorem GlobalTheory.SumDeg.val_rigK {y : (TK R).left} {J} (hJ : Good (sL D₁ D₂ P a₁ a₂) y J)
    {J₁} (hJ₁ : Good D₁.P.L y J₁) {J₂} (hJ₂ : Good D₂.P.L y J₂) :
    val (sumPre D₁ D₂ P a₁ a₂ h).rigK (𝟙 _) y J =
      chg₂ D₁.P.L D₂.P.L a₁.left a₂.left y J J₁ J₂ (1 : TK R ⟶ P.A).left *
        (val D₁.rigK (𝟙 _) y J₁ * val D₂.rigK (𝟙 _) y J₂) := by sorry
