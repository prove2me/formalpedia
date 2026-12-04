-- Prove2me | Theorems.hex_d6.hex_84.Thm_GlobalTheory_AbPartSym_val_sym_move
-- name    : GlobalTheory.AbPartSym.val_sym_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:44:22.577307+00:00
-- url     : https://prove2.me/theorems/d684ecff-2735-558c-8c46-6b24d7f8a312
-- title:
--   Ab Part Sym: val sym move
-- statement:
--   The Ab Part Sym construction uses the val sym move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AbelianPartIsoCarriesSymmetryValues.lean#L50-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AbelianPartIsoCarriesSymmetryValues.lean#L50-L94

import Mathlib
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartIsoCarriesSymmetryValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.Ex.AbPartIso
noncomputable section
open GlobalTheory GlobalTheory.AbPartSym
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}

theorem GlobalTheory.AbPartSym.val_sym_move (hG : GlobalFnsSt) {T : Over (Sp R)} (g : T ⊗ D.P.A ⟶ D'.P.A)
    (hg : ∀ (Z : Over (Sp R)) (t : Z ⟶ T) (x y : Z ⟶ D.P.A), lift t (x * y) ≫ g = (lift t x ≫ g) * (lift t y ≫ g))
    (w : LB.Iso (D.P.L.pull (snd T D.P.A).left) (D'.P.L.pull g.left)) (hw : w.IsGen) {Z : Over (Sp R)} (t : Z ⟶ T)
    (x : Z ⟶ D.P.A) {z : Z.left} {J J'} (hJ : Good D.P.L z J) (hJ' : Good D'.P.L z J') :
    val D'.sym (lift t x ≫ g).left z J' =
      gw w (lift t x⁻¹).left z (J' (lift t x⁻¹ ≫ g).left) (fun _ => J (x⁻¹).left) *
        (gw w (lift t x).left z (J' (lift t x ≫ g).left) (fun _ => J x.left))⁻¹ * val D.sym x.left z J := by sorry
