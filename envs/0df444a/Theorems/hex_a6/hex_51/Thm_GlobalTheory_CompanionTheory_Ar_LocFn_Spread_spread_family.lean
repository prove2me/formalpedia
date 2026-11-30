-- Prove2me | Theorems.hex_a6.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_spread_family
-- name    : GlobalTheory.CompanionTheory.Ar.LocFn.Spread.spread_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:02.811739+00:00
-- url     : https://prove2.me/theorems/a6511ec7-e3dd-5da8-af73-c8006cd9da03
-- title:
--   Spread: spread family
-- statement:
--   The Spread construction uses the spread family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FramePointMultiplicityCompat.lean#L255-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FramePointMultiplicityCompat.lean#L255-L386

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.CompanionTheory.Ar.LocFn.Spread.spread_family (Y : Model Xo c β) {S : Type} [CommRing S] [Algebra c.F S] (z : Formalism.L2.Pj.FrPt Xo c S)
    (q : Ideal S) [q.IsPrime] {R : Type} [CommRing R] (x : Sp R ⟶ Y.X) (θ : R →+* Localization.AtPrime q)
    (σ : E →+* ℂ) (e : Fin (D.mult σ) → (epsAt x ⟶ Y.t.G))
    (C : Matrix (Fin (D.mult σ)) (Fin (D.mult σ)) (Localization.AtPrime q)) (g₀ : S)
    (θ₀ : R →+* Localization.Away g₀) (ι : Localization.Away g₀ →+* Localization.AtPrime q)
    (hι : ι.comp (algebraMap S _) = algebraMap S _) (hιθ : ι.comp θ₀ = θ)
    (hθ₀ : spMap θ₀ ≫ x = spMap (algebraMap S (Localization.Away g₀)) ≫ zPt z ≫ Y.j)
    (ht : ∀ i, IsTanAt Y.t.G x (e i)) (hC : IsUnit C.det)
    (hyp : ∀ i, ∃ V : Sp (DualNumber (Localization.AtPrime q)) ⟶ Xo.univ.t.G.left,
      Tied Y (spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z) V
        (spMap (Formalism.L2.Pj.dualMap θ) ≫ (e i).left) ∧
      Formalism.L2.Pj.IsCombAt (spMap (algebraMap S (Localization.AtPrime q)) ≫ z.x)
        (fun k => spMap (Formalism.L2.Pj.dualMap (algebraMap S (Localization.AtPrime q))) ≫ z.u σ k) (C i) V) :
    ∃ (Z : Finset (Localization.Away g₀)) (d : Localization.Away g₀), (∀ b ∈ Z, ι b = 0) ∧ IsUnit (ι d) ∧
      ∀ (B : Type) [CommRing B] (ρ : Localization.Away g₀ →+* B), (∀ b ∈ Z, ρ b = 0) → IsUnit (ρ d) →
        ∃ C' : Matrix (Fin (D.mult σ)) (Fin (D.mult σ)) B, IsUnit C'.det ∧
          ∀ i, ∃ V : Sp (DualNumber B) ⟶ Xo.univ.t.G.left,
            Tied Y (spMap (ρ.comp (algebraMap S _)) ≫ zPt z) V
              (spMap (Formalism.L2.Pj.dualMap (ρ.comp θ₀)) ≫ (e i).left) ∧
            Formalism.L2.Pj.IsCombAt (spMap (ρ.comp (algebraMap S _)) ≫ z.x)
              (fun k => spMap (Formalism.L2.Pj.dualMap (ρ.comp (algebraMap S _))) ≫ z.u σ k) (C' i) V := by sorry
