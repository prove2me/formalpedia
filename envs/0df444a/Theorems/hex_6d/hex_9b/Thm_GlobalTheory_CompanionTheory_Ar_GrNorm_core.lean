-- Prove2me | Theorems.hex_6d.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_core
-- name    : GlobalTheory.CompanionTheory.Ar.GrNorm.core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:53:45.681027+00:00
-- url     : https://prove2.me/theorems/6d9b0e30-2c9a-5750-9eb6-03fefa6ded43
-- title:
--   Gr Norm: core
-- statement:
--   The Gr Norm construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptInteriorFlag.lean#L274-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptInteriorFlag.lean#L274-L314

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_3f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExistsStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GrNorm
open scoped ComplexOrder Matrix
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ} {V : Type} [AddCommGroup V]
  [Module ℂ V]
variable {A : Subring Ω} {φ : A →+* ℂ} {Lm : Submodule A E} {val : E → V}

theorem GlobalTheory.CompanionTheory.Ar.GrNorm.core (h0 : val 0 = 0) (hadd : ∀ e ∈ Lm, ∀ e' ∈ Lm, val (e + e') = val e + val e')
    (hsm : ∀ a : A, ∀ e ∈ Lm, val ((a : Ω) • e) = φ a • val e) (hloc : ∀ a : A, φ a ≠ 0 → IsUnit a)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hh : ∀ v w, h w v = starRingEnd ℂ (h v w)) (hp : ∀ v, v ≠ 0 → 0 < (h v v).re)
    (Vq : Submodule A E) (hVL : Vq ≤ Lm)
    (hfr : ∀ b : Fin r → E, LinearIndependent Ω b → Vq = Submodule.span A (Set.range b) →
      LinearIndependent ℂ fun k => val (b k))
    {b₀ b : Fin r → E} (hb₀ : LinearIndependent Ω b₀) (hb : LinearIndependent Ω b)
    (hV : Vq = Submodule.span A (Set.range b)) (hf : ∀ s, flagStep Ω b s = flagStep Ω b₀ s) (i : Fin r)
    {t : Ω} (ht : t ≠ 0) (h1 : b i - t • b₀ i ∈ flagStep Ω b₀ i) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ (t' : Ω) (ν' : ℝ),
      (∃ (b' : Fin r → E) (Γ : Matrix (Fin r) (Fin r) ℂ), (∀ s, flagStep Ω b' s = flagStep Ω b₀ s) ∧
        LinearIndependent Ω b' ∧ Vq = Submodule.span A (Set.range b') ∧ b' i - t' • b₀ i ∈ flagStep Ω b₀ i ∧
        Γ = gramOf h val b' ∧ Γ.PosDef ∧ ν' = Real.sqrt (leadMinor Γ (i + 1) / leadMinor Γ i)) ↔
      ∃ u : ℂ, u ≠ 0 ∧ (∃ a : A, (a : Ω) = t' / t ∧ φ a = u) ∧ ν' = ‖u‖ * ν := by sorry
