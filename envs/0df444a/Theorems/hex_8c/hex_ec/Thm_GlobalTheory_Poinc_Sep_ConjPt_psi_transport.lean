-- Prove2me | Theorems.hex_8c.hex_ec.Thm_GlobalTheory_Poinc_Sep_ConjPt_psi_transport
-- name    : GlobalTheory.Poinc.Sep.ConjPt.psi_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:57:19.697906+00:00
-- url     : https://prove2.me/theorems/8cec902e-e958-56bf-858f-ebe651eb6fbd
-- title:
--   Conj Pt: psi transport
-- statement:
--   The Conj Pt construction uses the psi transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L568-L665
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIsoCarriesSharpPointsToConjugates.lean#L568-L665

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ConjPt
open GlobalTheory.UT.SymFrame
open GlobalTheory.VVRank
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V} {K : Type} [Field K] {B : Over (Sp K)} [GrpObj B]

theorem GlobalTheory.Poinc.Sep.ConjPt.psi_transport [IsNoetherianRing V] (hB : Function.Surjective B.hom.appTop.hom) {N : ℕ} (hN : Odd N)
    {b : 𝟙_ (Over (Sp V)) ⟶ D.P.A} (hb : b ^ N = 1) (Ψ : LB.Gen (psiLB D.P N b)) (hΨ : Ψ.IsGen)
    (nΨ : ∀ κ : LB.Gen (kapLB D (𝟙 D.P.A ^ N) (N ^ 2) 1), Normd κ → ∀ (T : Over (Sp V)) (z : T.left) (J),
      Good D.P.L z J → val Ψ (1 : T ⟶ D.P.A).left z J ^ N * val κ (toUnit T ≫ b).left z J = 1)
    (ev ev' : V →+* K) (hev : ∀ x, ev x ^ (N ^ 2) = 1 → ev' x = ev x) {p p' : B.left ⟶ D.P.A.left}
    (hp : IsGrpPullback B D.P.A (spMap ev) p) (hp' : IsGrpPullback B D.P.A (spMap ev') p')
    (ω : LB.Gen (LB.LinComb D.P.L ![p', p] ![1, -1])) (hω : ω.IsGen)
    {β : 𝟙_ (Over (Sp K)) ⟶ B} (hβ : β.left ≫ p = spMap ev ≫ b.left) (hβ' : β.left ≫ p' = spMap ev' ≫ b.left)
    (y : 𝟙_ (Over (Sp K)) ⟶ B) (z : (𝟙_ (Over (Sp K))).left) (J) (hJ : Good D.P.L z J) :
    val Ψ (y.left ≫ p') z J = val Ψ (y.left ≫ p) z J * val ω y.left z J ^ N * (val ω (β * y).left z J ^ N)⁻¹ := by sorry
