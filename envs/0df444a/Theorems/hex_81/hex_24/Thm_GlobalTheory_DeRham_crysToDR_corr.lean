-- Prove2me | Theorems.hex_81.hex_24.Thm_GlobalTheory_DeRham_crysToDR_corr
-- name    : GlobalTheory.DeRham.crysToDR_corr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:27:47.540064+00:00
-- url     : https://prove2.me/theorems/81240c46-d4d5-5b55-8f95-ea746f387305
-- title:
--   De Rham: crys To DR corr
-- statement:
--   The De Rham construction uses the crys To DR corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L669-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L669-L681

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
variable (κ : DividedPowers I) {t : S ⟶ Sp R} {A₀ B₀ : Over S} [GrpObj A₀] [GrpObj B₀]
  {A A' A'' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj A''] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {i'' : A₀.left ⟶ A''.left} {j : B₀.left ⟶ B.left}

theorem GlobalTheory.DeRham.crysToDR_corr (h : IsGrpPullback A₀ A t i) {κ' : DividedPowers I'} {t' : S' ⟶ Sp R'}
    {C₀ : Over S'} [GrpObj C₀] {C : Over (Sp R')} [GrpObj C] {l : C₀.left ⟶ C.left}
    (h' : IsGrpPullback C₀ C t' l) {σ : R →+* R'} {b₀ : S' ⟶ S} {b : Sp R' ⟶ Sp R}
    {φ₀ : C₀.left ⟶ A₀.left} {φ : C.left ⟶ A.left} (m : GrpMor κ t A₀ κ' t' C₀ σ b₀ φ₀)
    (n : GrpMor (dp0 R) (𝟙 _) A (dp0 R') (𝟙 _) C σ b φ) (e : l ≫ φ = φ₀ ≫ i) {d : Crys κ t A₀}
    {d' : Crys κ' t' C₀} (hd : m.Corr d d') : n.Corr (crysToDR κ h d) (crysToDR κ' h' d') := by sorry
