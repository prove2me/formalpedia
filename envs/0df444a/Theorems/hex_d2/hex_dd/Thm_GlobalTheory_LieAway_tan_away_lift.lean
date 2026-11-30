-- Prove2me | Theorems.hex_d2.hex_dd.Thm_GlobalTheory_LieAway_tan_away_lift
-- name    : GlobalTheory.LieAway.tan_away_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:09.270882+00:00
-- url     : https://prove2.me/theorems/d2dde0fc-f482-5cba-a373-e73a31296927
-- title:
--   Lie Away: tan away lift
-- statement:
--   The Lie Away construction uses the tan away lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTangentIffTanS.lean#L145-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTangentIffTanS.lean#L145-L158

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [∀ s : R, Smooth (Chart.Gs G s).hom]

theorem GlobalTheory.LieAway.tan_away_lift (r : R) (hr : Nonempty (Chart.Chart (Chart.Gs G r)))
    {y : Chart.sp (R₀ := R) (DualNumber (Localization.Away r)) ⟶ G} (hy : Chart.TanS y) :
    ∃ N : ℕ, ∃ w : Chart.sp (R₀ := R) (DualNumber R) ⟶ G, Chart.TanS w ∧
      Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away r))) ≫ w =
        Chart.spMap (Chart.scaleS (S := R) (algebraMap R (Localization.Away r) r ^ N)) ≫ y := by sorry
