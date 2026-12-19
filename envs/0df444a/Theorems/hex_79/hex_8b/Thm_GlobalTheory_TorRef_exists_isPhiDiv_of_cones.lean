-- Prove2me | Theorems.hex_79.hex_8b.Thm_GlobalTheory_TorRef_exists_isPhiDiv_of_cones
-- name    : GlobalTheory.TorRef.exists_isPhiDiv_of_cones
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:35:48.722307+00:00
-- url     : https://prove2.me/theorems/798b3f54-0b13-5071-86b2-cfbf4efa13e9
-- title:
--   Tor Ref: exists is Phi Div of cones
-- statement:
--   The Tor Ref construction uses the exists is Phi Div of cones property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearFormsOnCones.lean#L16-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearFormsOnCones.lean#L16-L61

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_69.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrderStatement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatibleStatement
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_98.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnCones
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.exists_isPhiDiv_of_cones : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : Datum H) (l : Level H)
    (Xo : Moduli D l) (c : Coeff l) (Z : GMod Xo c)
    (Cn : ∀ (X : Type) [AddCommGroup X] [Module (NumberField.RingOfIntegers E) X] [Module.Finite (NumberField.RingOfIntegers E) X] (m : ℕ),
      (Fin m → LinearMap.BilinForm ℤ X) → Prop) (ψ : GlobalTheory.LocM.InvFun (NumberField.RingOfIntegers E)),
    (∀ (X : Type) [AddCommGroup X] [Module (NumberField.RingOfIntegers E) X] [Module.Finite (NumberField.RingOfIntegers E) X]
        [Module.Projective (NumberField.RingOfIntegers E) X], Module.finrank (NumberField.RingOfIntegers E) X ≤ min D.p D.q →
      ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), Cn X m γ →
        ∃ ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ, ∀ be : LinearMap.BilinForm ℤ X, (∀ y z, be y z = be z y) →
          (∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ GlobalTheory.PolFan.toReal be = ∑ i, c i • GlobalTheory.PolFan.toReal (γ i)) →
            ψ.evalZ be = ℓ be ∧ 0 ≤ ℓ be) →
    HasCones Cn Z → ∃ BD, IsPhiDiv ψ Z BD := by sorry
