-- Prove2me | Theorems.hex_a1.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_famExp_of_inverse
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.famExp_of_inverse
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:09:17.110869+00:00
-- url     : https://prove2.me/theorems/a1ea4b33-235f-47cd-919a-006f77184e1f
-- title:
--   Exp Loc: fam Exp of inverse
-- statement:
--   The Exp Loc construction uses the fam Exp of inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFamilyExponentialLocally.lean#L373-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFamilyExponentialLocally.lean#L373-L497

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChartStatement
import Definitions.hex_2d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_38.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocally
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {g n : ℕ}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)} {b₀ : Fin n → ℂ}
variable {V : G.left.Opens} {t : Fin g → Γ(G.left, V)} {N : ℕ} {f : Fin N → Γ(G.left, V)} {ε δ ρ : ℝ}
  {Ψ : ∀ b : Fin n → ℂ, (Fin g → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G)}

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.famExp_of_inverse (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hρδ : ρ ≤ δ)
    (hΨ : IsHolTo (ball b₀ ε ×ˢ ball (0 : Fin g → ℂ) ε) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => (Ψ bz.1 bz.2).left))
    (hder : ∀ b ∈ ball b₀ ε, ∀ a : Fin g, IsDerivAt0 (fun z => (Ψ b z).left) (Pi.single a 1)
      (spMap (dualMap (ψ b)) ≫ (M.pt (Pi.single a 1)).left))
    (hV : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, ⊤ ≤ (Ψ b z).left ⁻¹ᵁ V)
    (ht : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, coord V t (Ψ b z) = z)
    (hret : ∀ b ∈ ball b₀ δ, ∀ x : Over.mk (spMap (ψ b)) ⟶ G, ⊤ ≤ x.left ⁻¹ᵁ V →
      (∀ j, ‖valAt' x.left V (f j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ) →
      coord V t x ∈ ball (0 : Fin g → ℂ) ε ∧ x = Ψ b (coord V t x))
    (L Λ : (Fin n → ℂ) × (Fin g → ℂ) → (Fin g → ℂ))
    (hA : ∀ b ∈ ball b₀ ρ, ∀ z ∈ ball (0 : Fin g → ℂ) ρ, Λ (b, z) ∈ ball (0 : Fin g → ℂ) ε ∧ L (b, Λ (b, z)) = z ∧
      Λ (b, L (b, z)) = z ∧ AnalyticAt ℂ Λ (b, z) ∧ AnalyticAt ℂ L (b, z))
    (hB : ∀ b ∈ ball b₀ ρ, L (b, 0) = 0 ∧ Λ (b, 0) = 0 ∧
      HasFDerivAt (fun z => Λ (b, z)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 ∧
      ∀ j, ‖valAt' (Ψ b 0).left V (f j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ)
    (hC : ∀ b ∈ ball b₀ ρ, ∀ z ∈ ball (0 : Fin g → ℂ) ρ, ∀ w ∈ ball (0 : Fin g → ℂ) ρ, z + w ∈ ball (0 : Fin g → ℂ) ρ →
      Ψ b (Λ (b, z + w)) = Ψ b (Λ (b, z)) * Ψ b (Λ (b, w))) :
    Nonempty (FamExp G M (ball b₀ ρ) ψ) := by sorry
