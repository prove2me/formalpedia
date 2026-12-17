-- Prove2me | Theorems.hex_75.hex_cc.Thm_GlobalTheory_LocM_FJ_exists_multiWit
-- name    : GlobalTheory.LocM.FJ.exists_multiWit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:37:26.95307+00:00
-- url     : https://prove2.me/theorems/75cc82ce-45bf-5934-bd3e-2d9c02ac87f1
-- title:
--   FJ: exists multi Wit
-- statement:
--   The FJ construction uses the exists multi Wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyMultiWitOfArcWit.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyMultiWitOfArcWit.lean#L122-L128

import Mathlib
import Definitions.hex_cb.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeffSpecAlgebraMapOfNeg
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_8c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyMultiWitOfArcWit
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

theorem GlobalTheory.LocM.FJ.exists_multiWit {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
    {i₀ : Idx H p} {Z : Mdl Y i₀} {F : DVF p} (t : CuspOn Z F) (hY : (Y Z.i).N4) {γ : t.Forms} (h : γ ∈ t.Dir) :
    ∃ y, Nonempty (MultiWit (Y Z.i) (withForm t.a γ h) (fun _ : Fin 1 => γ.1) (Ideal.span {PowerSeries.X})
      (PowerSeries.C (R := F.O)) (fun _ => PowerSeries.X) F.toLaurent y) := by sorry
