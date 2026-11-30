-- Prove2me | Theorems.hex_6a.hex_3e.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_L_mem
-- name    : GlobalTheory.CompanionTheory.HopfC.Wedge.L_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:00:30.291412+00:00
-- url     : https://prove2.me/theorems/6a3e5794-8a73-52fa-bcf1-73996bac5ea4
-- title:
--   Wedge: L mem
-- statement:
--   The Wedge construction uses the L mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L119-L122

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
variable {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}

theorem GlobalTheory.CompanionTheory.HopfC.Wedge.L_mem {J : Type} (b : J → H 1) {T : Set J} {i : J} (hi : i ∈ T) (n : ℕ) (z : H n) :
    L n (b i) z ∈ M L b T n := by sorry
