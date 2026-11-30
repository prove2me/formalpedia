-- Prove2me | Theorems.hex_6e.hex_c8.Thm_GlobalTheory_TorsionZero_chart_facts
-- name    : GlobalTheory.TorsionZero.chart_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:42:32.656012+00:00
-- url     : https://prove2.me/theorems/6ec89e81-bf90-44ca-834c-1365f75a292c
-- title:
--   Torsion Zero: chart facts
-- statement:
--   The Torsion Zero construction uses the chart facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L273-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/CardZerosOnTorsionCosetLe.lean#L273-L330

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

theorem GlobalTheory.TorsionZero.chart_facts [IsIntegral X] [SetLike.GradedMonoid 𝒜] (hL : L.IsLB)
    (hρc : ∀ j a, ρ j (algebraMap K R a) = constFn p _ a)
    (hρ : ∀ j e (s : (lbPow L e).Sec), ρ j (Φ e s) = s.f j) {N : ℕ} {σ : Type}
    (s : σ → (lbPow L N).Sec) (i : σ) (hi : genericPoint X ∈ Out.nonzeroLocus (s i))
    [Algebra K Γ(X, Out.nonzeroLocus (s i))]
    (halg : ∀ a, algebraMap K Γ(X, Out.nonzeroLocus (s i)) a = constFn p _ a)
    (r : σ → Γ(X, Out.nonzeroLocus (s i)))
    (hr : ∀ j k, resG X (inf_le_right : Out.nonzeroLocus (s i) ⊓ (lbPow L N).U k ≤ _) ((s j).f k) =
      resG X inf_le_left (r j) * resG X inf_le_right ((s i).f k))
    (hgen : Function.Surjective (MvPolynomial.aeval r : MvPolynomial σ K →ₐ[K] _)) :
    r i = 1 ∧ (∀ n (G : MvPolynomial σ K), G.IsHomogeneous n →
        (MvPolynomial.aeval (fun j => (Φ N (s j) : R)) G = 0 ↔ MvPolynomial.aeval r G = 0)) ∧
      ∀ e, ∀ y ∈ 𝒜 (N * e), ∃ (n : ℕ) (G : MvPolynomial σ K), G.IsHomogeneous (n + e) ∧
        y * (Φ N (s i) : R) ^ n = MvPolynomial.aeval (fun j => (Φ N (s j) : R)) G := by sorry
