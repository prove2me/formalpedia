-- Prove2me | Theorems.hex_bc.hex_0c.Thm_GlobalTheory_TorsionZero_exists_ev
-- name    : GlobalTheory.TorsionZero.exists_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:57.792543+00:00
-- url     : https://prove2.me/theorems/bc0c822c-c14a-4f83-92ff-0d35f8fe2cea
-- title:
--   Torsion Zero: exists ev
-- statement:
--   The Torsion Zero construction uses the exists ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L219-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L219-L241

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
variable {K : Type} [Field K] {X : Scheme.{0}} (p : X ⟶ Sp K) {L : LB X}
  {R : Type} [CommRing R] [Algebra K R] {𝒜 : ℕ → Submodule K R}
  (Φ : ∀ e : ℕ, (lbPow L e).Sec ≃ 𝒜 e)
  (ρ : ∀ j : PUnit → L.ι, R →+* Γ(X, (lbPow L 0).U j))

theorem GlobalTheory.TorsionZero.exists_ev (hL : L.IsLB) (hρc : ∀ j a, ρ j (algebraMap K R a) = constFn p _ a)
    (hρ : ∀ j e (s : (lbPow L e).Sec), ρ j (Φ e s) = s.f j) (z : Sp K ⟶ X) (hz : z ≫ p = 𝟙 _) :
    ∃ ev : R →ₐ[K] K, (∀ e (s : (lbPow L e).Sec), ev (Φ e s) ≠ 0 ↔ ⊤ ≤ z ⁻¹ᵁ Out.nonzeroLocus s) ∧
      ∀ e (s t : (lbPow L e).Sec) (V : X.Opens) (hV : ⊤ ≤ z ⁻¹ᵁ V) (r : Γ(X, V)),
        (∀ k, resG X (inf_le_right : V ⊓ (lbPow L e).U k ≤ _) (s.f k) =
          resG X inf_le_left r * resG X inf_le_right (t.f k)) →
        ev (Φ e s) = val z V hV r * ev (Φ e t) := by sorry
