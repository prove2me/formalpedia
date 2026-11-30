-- Prove2me | Theorems.hex_c0.hex_f9.Thm_GlobalTheory_ArcPull_prod_delta_zero
-- name    : GlobalTheory.ArcPull.prod_delta_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:56.341962+00:00
-- url     : https://prove2.me/theorems/c0f9290c-a6b3-5c29-bc7b-1de2aceba3a3
-- title:
--   Arc Pull: prod delta zero
-- statement:
--   The Arc Pull construction uses the prod delta zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsFibreIso.lean#L76-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsFibreIso.lean#L76-L94

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]

theorem GlobalTheory.ArcPull.prod_delta_zero (k : ℕ) (α α₁ : D.X) (m : TF (R := R) F ⟶ D.P.A) {U : Type} [CommGroup U]
    (h : ((TF (R := R) F).left ⟶ D.P.A.left) → U) :
    ∏ i, h ((DegPre.zF D F).left ≫ Sum.elim (DegPre.famφ D F α₁)
        (fun i => (DegPre.trPt D F m).left ≫ DegPre.famφ D F α i) i) ^ DegPre.deltaε k i =
      (h (cP D _ α * m).left)⁻¹ * h (cP D (TF (R := R) F) α).left * h m.left * (h (1 : TF (R := R) F ⟶ D.P.A).left)⁻¹ *
        (h (1 : TF (R := R) F ⟶ D.P.A).left ^ k * (h m.left ^ k)⁻¹) := by sorry
