-- Prove2me | Theorems.hex_55.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_compare
-- name    : GlobalTheory.CompanionTheory.Ar.GrNorm.compare
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:53:55.313147+00:00
-- url     : https://prove2.me/theorems/556dda2a-a7ca-5fe8-a6e2-572dade29d52
-- title:
--   Gr Norm: compare
-- statement:
--   The Gr Norm construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptInteriorFlag.lean#L221-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptInteriorFlag.lean#L221-L272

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

theorem GlobalTheory.CompanionTheory.Ar.GrNorm.compare (h0 : val 0 = 0) (hadd : ∀ e ∈ Lm, ∀ e' ∈ Lm, val (e + e') = val e + val e')
    (hsm : ∀ a : A, ∀ e ∈ Lm, val ((a : Ω) • e) = φ a • val e) (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    {b₀ b b' : Fin r → E} (hb₀ : LinearIndependent Ω b₀) (hb : LinearIndependent Ω b)
    (hb' : LinearIndependent Ω b') (hbL : ∀ k, b k ∈ Lm)
    (hs : Submodule.span A (Set.range b) = Submodule.span A (Set.range b'))
    (hf : ∀ s, flagStep Ω b s = flagStep Ω b₀ s) (hf' : ∀ s, flagStep Ω b' s = flagStep Ω b₀ s) (i : Fin r)
    {t t' : Ω} (h1 : b i - t • b₀ i ∈ flagStep Ω b₀ i) (h2 : b' i - t' • b₀ i ∈ flagStep Ω b₀ i) :
    ∃ a : A, IsUnit a ∧ (a : Ω) * t = t' ∧
      Real.sqrt (leadMinor (gramOf h val b') (i + 1) / leadMinor (gramOf h val b') i) =
        ‖φ a‖ * Real.sqrt (leadMinor (gramOf h val b) (i + 1) / leadMinor (gramOf h val b) i) := by sorry
