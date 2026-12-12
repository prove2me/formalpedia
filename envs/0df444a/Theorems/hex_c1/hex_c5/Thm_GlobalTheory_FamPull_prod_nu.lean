-- Prove2me | Theorems.hex_c1.hex_c5.Thm_GlobalTheory_FamPull_prod_nu
-- name    : GlobalTheory.FamPull.prod_nu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:19:27.809102+00:00
-- url     : https://prove2.me/theorems/c1c5b28d-701b-52f1-a66c-095e82fb90cd
-- title:
--   Fam Pull: prod nu
-- statement:
--   The Fam Pull construction uses the prod nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L355-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L355-L363

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FamPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open GlobalTheory.ArcPull
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {hD : IsPullDeg φ D D'} {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
open GlobalTheory.UT GlobalTheory.UT.SymFrame

theorem GlobalTheory.FamPull.prod_nu {Y : Over (Sp R)} (x : Y ⟶ D.P.A) (n : ℕ) {U : Type} [CommGroup U] (h : (Y.left ⟶ D.P.A.left) → U) :
    ∏ k : Fin 4, h (x.left ≫ ![(𝟙 D.P.A ^ (n + 1)).left, (𝟙 D.P.A ^ n).left, 𝟙 _, (1 : D.P.A ⟶ D.P.A).left] k) ^
      (![1, -1, -(2 * (n : ℤ) + 1), 2 * (n : ℤ) + 1] : Fin 4 → ℤ) k =
    h (x ^ n * x).left * (h (x ^ n).left)⁻¹ * h x.left ^ (-(2 * (n : ℤ) + 1)) *
      h (1 : Y ⟶ D.P.A).left ^ (2 * (n : ℤ) + 1) := by sorry
