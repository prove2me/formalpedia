-- Prove2me | Theorems.hex_92.hex_18.Thm_GlobalTheory_CM_ExObj_exists_ten_exp
-- name    : GlobalTheory.CM.ExObj.exists_ten_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:37:46.923757+00:00
-- url     : https://prove2.me/theorems/9218c184-951f-58ae-aa8b-6fb8692891d3
-- title:
--   Ex Obj: exists ten exp
-- statement:
--   The Ex Obj construction uses the exists ten exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmPointObjectExistsOfLaws.lean#L61-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmPointObjectExistsOfLaws.lean#L61-L89

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodReductionModelCmPeriodFibreStatement
import Definitions.hex_97.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmTensorLatticeCurvePrincipalTripleStatement
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_25.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsExpPush
import Definitions.hex_fb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTensorProductHomOfCmCurveHomFamily
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_4a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmDatumFormSqrtNegDPurePeriod
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_ca.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHermFormCurve
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsTenBaseChange
import Definitions.hex_aa.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieMultTensorOfFinrank
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_16.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MapRtEqNegIff
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointObjectExistsOfLaws
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.ExObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.ExObj.exists_ten_exp (hT : ThetaUnifAV) (hL : Out.Laws) {R : Type} [CommRing R] [IsNoetherianRing R] {ω : R}
    (C : Ell H R ω) (σ : R →+* ℂ) {ω' : ℂ} (C' : Ell H ℂ ω') (π : C'.P.A.left ⟶ C.P.A.left)
    (u₀ : HolUnif C'.P.A C'.P.L C'.P.g) (c : ℂ) (D : Datum H) (ε : ℤˣ) (hm : EllMap C' C σ π) (hc : c ≠ 0)
    (hu : PureType.IsQuadLattice u₀.Λ H.d c) (hε : 0 < ((ε : ℤ) : ℝ) * ω'.im)
    (hD : (D.q = 0 ∧ 2 * ω' - 1 = H.rt0) ∨ (D.p = 0 ∧ 2 * ω' - 1 = -H.rt0)) :
    ∃ (h : D.La → D.La → OK H) (T : PAT H (Sp R)) (t : IsTen C D h T) (g : ℕ) (ty : Fin g → (E →+* ℂ))
      (P : D.La →+ (Fin g → ℂ)) (e : (Fin g → ℂ) → (Over.mk (spMap σ) ⟶ T.t.G)),
      IsKForm D ε h ∧ IsTypeFn H D.p D.q ty ∧ IsExp T σ D ty P e ∧
      (∀ a (z : ℂ), (e (z • P a)).left = (u₀.ex (fun _ => c * z)).left ≫ π ≫ (t.ten.tmul a).left) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (f : D.La →+ V), (∀ a, f (H.w0 • a) = ω' • f a) →
        ∃ F : (Fin g → ℂ) →ₗ[ℂ] V, ∀ a, F (P a) = f a := by sorry
