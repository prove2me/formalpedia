-- Prove2me | Theorems.hex_80.hex_7d.Thm_GlobalTheory_Ex_ThetaSeries_isThetaPt_of_data
-- name    : GlobalTheory.Ex.ThetaSeries.isThetaPt_of_data
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:57:22.957355+00:00
-- url     : https://prove2.me/theorems/807da75b-dcba-5bdf-9f45-952326587ef4
-- title:
--   Theta Series: is Theta Pt of data
-- statement:
--   The Theta Series construction uses the is Theta Pt of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaConstantsEqDegenerationSeries.lean#L300-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaConstantsEqDegenerationSeries.lean#L300-L317

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisingFactorStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeries
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaSeries
open GlobalTheory.UT GlobalTheory.UT.SymFrame ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {T : Over S}

theorem GlobalTheory.Ex.ThetaSeries.isThetaPt_of_data (P : PolAV S) [Subsingleton T.left] {k : ℕ} {I : Type} {x : I → (T ⟶ P.A)}
    {v : I → Γ(T.left, ⊤)} (ho : Odd k) (hu : IsUnit (k : Γ(T.left, ⊤))) {a : ℤ} (ha : a = (k : ℤ) ^ 2)
    (th : LB.Sec (LPow P.A P.L 1 T)) (s₁ : LB.Sec (LPow P.A P.L a T))
    (α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![(snd T P.A).left, (snd T P.A ^ k).left] ![a, -1]))
    (τ : LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => (1 : T ⟶ P.A).left) (fun _ => a)))
    (U : I → ThetaGrp P.A P.L a T) (s₂ : I → LB.Sec (LPow P.A P.L a T)) (w : I → Γ(T.left, ⊤)) (u : Γ(T.left, ⊤)ˣ)
    (H : IsGenSec P.A P.L 1 th ∧ α.IsGen ∧ τ.IsGen ∧
      IsTwistPull P.A P.L (mulT P.A T k) (snd T P.A ^ k) (lift_snd _ _) a 1 α th s₁ ∧
      (∀ i, SymLift P.A P.L a (k ^ 2) (x i) (U i)) ∧ (∀ i, IsActOf P.A P.L a (U i) s₁ (s₂ i)) ∧
      (∀ i, IsValueAt P.A P.L a (s₂ i) 1 τ (w i)) ∧ ∀ i, v i = (u : Γ(T.left, ⊤)) * w i) :
    IsThetaPt P k x v := by sorry
