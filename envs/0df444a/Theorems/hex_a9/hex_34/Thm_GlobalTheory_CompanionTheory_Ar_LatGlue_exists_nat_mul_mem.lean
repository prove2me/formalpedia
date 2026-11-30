-- Prove2me | Theorems.hex_a9.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_exists_nat_mul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.LatGlue.exists_nat_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:05:40.683166+00:00
-- url     : https://prove2.me/theorems/a934a5a8-32d2-4605-a10c-7e9b40dda32f
-- title:
--   Lat Glue: exists nat mul mem
-- statement:
--   The Lat Glue construction uses the exists nat mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeGlueOverPrimes.lean#L108-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeGlueOverPrimes.lean#L108-L203

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.LatGlue.exists_nat_mul_mem [CharZero Ω] (hξ : IsCptGen ξ) (W : X.Opens) (hW : IsAffineOpen W) (a : Ω)
    (h : ∀ q : Cpt ξ, q.1 ∈ W → (∀ n : ℕ, n.Prime → ¬ InFibre ξ n q) → a ∈ regAt ξ q) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ W → (m : Ω) * a ∈ regAt ξ q := by sorry
