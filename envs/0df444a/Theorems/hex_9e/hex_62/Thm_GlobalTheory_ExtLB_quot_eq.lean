-- Prove2me | Theorems.hex_9e.hex_62.Thm_GlobalTheory_ExtLB_quot_eq
-- name    : GlobalTheory.ExtLB.quot_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:39:51.355192+00:00
-- url     : https://prove2.me/theorems/9e62a347-36ad-549d-b408-ee447b0566b8
-- title:
--   Ext LB: quot eq
-- statement:
--   The Ext LB construction uses the quot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericSectionExtendsNormal.lean#L106-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GenericSectionExtendsNormal.lean#L106-L139

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
variable {L : LB X}

theorem GlobalTheory.ExtLB.quot_eq (hL : L.IsLB) {C : Type} [CommRing C] [IsLocalRing C] (g : A →+* C) (g' : B →+* C)
    {x : Sp A ⟶ X} {χ : Sp B ⟶ X} (hc : spMap g ≫ x = spMap g' ≫ χ) (e : LB.Gen (L.pull x)) (he : e.IsGen)
    (e' : LB.Gen (L.pull χ))
    (hv : ∀ z J, Good L z J → val (L := L) (φ := fun _ : PUnit => x) (ε := fun _ => 1) e (spMap g) z J =
      val (L := L) (φ := fun _ : PUnit => χ) (ε := fun _ => 1) e' (spMap g') z J)
    {i i' : L.ι} (h : ⊤ ≤ x ⁻¹ᵁ L.U i) (h' : ⊤ ≤ χ ⁻¹ᵁ L.U i') {d : ℕ} (s : H0 L d) :
    g (sv s x h * ((gv e h)⁻¹ ^ d).val) = g' (sv s χ h' * ((gv e' h')⁻¹ ^ d).val) := by sorry
