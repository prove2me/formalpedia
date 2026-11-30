-- Prove2me | Theorems.hex_b0.hex_93.Thm_P2M_GlobalTheory_ConstFam_delta__comp_465ccaa85cbb
-- name    : P2M_GlobalTheory_ConstFam_delta__comp_465ccaa85cbb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T15:36:54.297806+00:00
-- url     : https://prove2.me/theorems/b093934a-d37a-4401-83af-55acfaa3141c
-- title:
--   P2 M Global Theory Const Fam delta  comp 465ccaa85cbb: P2 M Global Theory Const Fam delta  comp 465ccaa85cbb
-- statement:
--   The P2 M Global Theory Const Fam delta  comp 465ccaa85cbb construction uses the P2 M Global Theory Const Fam delta  comp 465ccaa85cbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/StalkMapInjectiveOfFlat.lean#L210-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/StalkMapInjectiveOfFlat.lean#L210-L218

import Mathlib
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_e4.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFETranslateFeTranslate
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConstFam
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k} {a : ArcIn D l β k b}
  {P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})} [Module (𝓞 E) P.toPre.X]
  {oP : letI := H.starRing; P.toPre.OAct (𝓞 E)} {φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left}
  {he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A}
  {w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X} (hW : WitData a P oP φ he w e)
  (F : Type) [Field F] [Algebra (FractionRing (PowerSeries k)) F] (hG : GlobalFnsSt) {j : ℕ} (hj : 1 ≤ j)
include hW

theorem P2M_GlobalTheory_ConstFam_delta__comp_465ccaa85cbb (α mu : a.D₀.X) (i : Fin 4 ⊕ Fin 4) : DegPre.deltaφ P.toPre F j (e α) (e mu) i ≫ φ =
    ((DegPre.prB P.toPre F).left ≫ φ) ≫
      Sum.elim (a.D₀.famφB (α + j • mu)) (fun i => (trB a.D₀ mu).left ≫ a.D₀.famφB α i) i := by sorry

alias «GlobalTheory».«ConstFam».«deltaφ_comp» := P2M_GlobalTheory_ConstFam_delta__comp_465ccaa85cbb
