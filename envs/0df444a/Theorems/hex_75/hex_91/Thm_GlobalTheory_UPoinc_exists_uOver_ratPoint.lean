-- Prove2me | Theorems.hex_75.hex_91.Thm_GlobalTheory_UPoinc_exists_uOver_ratPoint
-- name    : GlobalTheory.UPoinc.exists_uOver_ratPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:43.185246+00:00
-- url     : https://prove2.me/theorems/7591c22b-ade8-577c-a382-74594f0a7bb5
-- title:
--   UPoinc: exists u Over rat Point
-- statement:
--   The UPoinc construction uses the exists u Over rat Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRatPointOfFiniteType.lean#L346-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRatPointOfFiniteType.lean#L346-L368

import Mathlib
import Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOverIff
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPolAVFiniteTypeSubring
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
attribute [instance] UTrait.ring UTrait.dom UTrait.loc

theorem GlobalTheory.UPoinc.exists_uOver_ratPoint (Xo : Moduli D l) (c : Coeff l) (x : Xo.XF c) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : ArithBase ℤ Ω) (R : Subalgebra ℤ Ω), R.FG ∧ (∀ z : Ω, ∃ a ∈ R, ∃ b ∈ R, z = a / b) ∧
      ∃ (P : PolAV (Sp R)) (u : Sp (ratHull R) ⟶ Xo.XF c), UOver Xo c P (toRat R) u ∧
        ∀ w, (spMap (ratHull R).val.toRingHom ≫ u) w = x := by sorry
