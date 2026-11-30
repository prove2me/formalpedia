-- Prove2me | Theorems.hex_d0.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_exists_matrix
-- name    : GlobalTheory.CompanionTheory.Ar.LatGlue.exists_matrix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:06:11.919862+00:00
-- url     : https://prove2.me/theorems/d0e0b482-7acb-4374-9a4b-ee657218fefc
-- title:
--   Lat Glue: exists matrix
-- statement:
--   The Lat Glue construction uses the exists matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeGlueOverPrimes.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeGlueOverPrimes.lean#L82-L97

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

theorem GlobalTheory.CompanionTheory.Ar.LatGlue.exists_matrix {r : ℕ} (b c : Fin r → E) (hc : LinearIndependent Ω c)
    (hs : Submodule.span Ω (Set.range b) ≤ Submodule.span Ω (Set.range c)) :
    ∃ A : Fin r → Fin r → Ω, (∀ i, b i = ∑ j, A i j • c j) ∧
      ∀ R : Subring Ω, (∀ i, b i ∈ Submodule.span R (Set.range c)) → ∀ i j, A i j ∈ R := by sorry
