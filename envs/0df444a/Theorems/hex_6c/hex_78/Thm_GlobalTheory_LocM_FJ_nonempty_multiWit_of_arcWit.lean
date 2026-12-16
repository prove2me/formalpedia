-- Prove2me | Theorems.hex_6c.hex_78.Thm_GlobalTheory_LocM_FJ_nonempty_multiWit_of_arcWit
-- name    : GlobalTheory.LocM.FJ.nonempty_multiWit_of_arcWit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:50:52.954158+00:00
-- url     : https://prove2.me/theorems/6c788c05-1950-508d-a85f-bd5e5152ec1a
-- title:
--   FJ: nonempty multi Wit of arc Wit
-- statement:
--   The FJ construction uses the nonempty multi Wit of arc Wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyMultiWitOfArcWit.lean#L74-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyMultiWitOfArcWit.lean#L74-L88

import Mathlib
import Definitions.hex_cb.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeffSpecAlgebraMapOfNeg
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_8c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyMultiWitOfArcWit
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory.ArcQ (Wit LieImg)
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {A : Type} [CommRing A] [IsDomain A] {b : O →+* A} {a : ArcIn Dw l β A b}
  {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {f : A →+* R} {R' : Type} [CommRing R'] {ι : R →+* R'}
  {y : Sp R' ⟶ Xo.XF c}

theorem GlobalTheory.LocM.FJ.nonempty_multiWit_of_arcWit {u : R} {χ : Sp R ⟶ Y.X} (W : ArcWit Y a I f u χ) (hy : y ≫ Y.j = spMap ι ≫ χ) :
    Nonempty (MultiWit Y a (fun _ : Fin 1 => a.be) I f (fun _ => u) ι y) := by sorry
