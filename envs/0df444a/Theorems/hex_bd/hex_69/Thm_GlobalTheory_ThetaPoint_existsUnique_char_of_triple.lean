-- Prove2me | Theorems.hex_bd.hex_69.Thm_GlobalTheory_ThetaPoint_existsUnique_char_of_triple
-- name    : GlobalTheory.ThetaPoint.existsUnique_char_of_triple
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:07:27.187072+00:00
-- url     : https://prove2.me/theorems/bd69c7e1-7427-42e4-bf99-338e93c549ac
-- title:
--   Theta Point: exists Unique char of triple
-- statement:
--   The Theta Point construction uses the exists Unique char of triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueThetaCharAtPoint.lean#L125-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueThetaCharAtPoint.lean#L125-L265

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_98.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHalfChar
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueThetaCharAtPoint
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ThetaPoint
open Matrix ReciprocityTheory.PTheta CanTh

theorem GlobalTheory.ThetaPoint.existsUnique_char_of_triple (hT : ThetaUnifAV) (hmul : Out.MulNSt) {E : Type} [Field E] [NumberField E]
    [IsCMField E] {H : Host E} {S : Scheme.{0}} (t : SAB H S) (hp : IsProper t.G.hom)
    (hA : Out.RelAmple t.G t.PP.L) (hK : Out.KTriv t.G t.PP.L) {g m : ℕ} {La : Type} [AddCommGroup La]
    (EF : La → La → ℤ) (b₀ : Fin m → ℂ) (P : La →+ (Fin g → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ S))
    (e : ∀ b, (Fin g → ℂ) → (Over.mk (y b) ⟶ t.G)) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La) (sgn : ℤˣ)
    (h τ : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ) (hadd : ∀ z w, e b₀ (z + w) = e b₀ z * e b₀ w)
    (hon : Function.Surjective (e b₀)) (hol : IsHolTo Set.univ fun z => (e b₀ z).left)
    (hker : ∀ z, e b₀ z = 1 ↔ z ∈ P.range)
    (hweil : ∀ (k : ℕ) (a a₂ : La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (EF a a₂ : ℂ) / k) →
      Out.WeilIs t.G t.PP.L k (e b₀ ((k : ℂ)⁻¹ • P a)) (e b₀ ((k : ℂ)⁻¹ • P a₂)) (unitOn c))
    (hbas : ∀ a b, EF (bas a) (bas b) = sgn * omegaStd a b) (hτ : ((τ b₀).map Complex.im).PosDef)
    (hh : ∀ k, (h b₀).mulVec (P (bas (Pi.single (.inl k) 1))) = Pi.single k 1 ∧
      (h b₀).mulVec (P (bas (Pi.single (.inr k) 1))) = (τ b₀).mulVec (Pi.single k 1)) :
    ∃ a b : Fin g → ℝ, (∀ i, a i = 0 ∨ a i = 1 / 2) ∧ (∀ i, b i = 0 ∨ b i = 1 / 2) ∧
      IsThetaFrame t.PP {b₀} y (fun b z => (e b z).left)
        (fun β z => thetaChar (τ β) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) ((h β).mulVec z)) ∧
      ∀ a' b' : Fin g → ℝ, (∀ i, a' i = 0 ∨ a' i = 1 / 2) → (∀ i, b' i = 0 ∨ b' i = 1 / 2) →
        IsThetaFrame t.PP {b₀} y (fun b z => (e b z).left)
          (fun β z => thetaChar (τ β) (fun i => (a' i : ℂ)) (fun i => (b' i : ℂ)) ((h β).mulVec z)) →
        a' = a ∧ b' = b := by sorry
