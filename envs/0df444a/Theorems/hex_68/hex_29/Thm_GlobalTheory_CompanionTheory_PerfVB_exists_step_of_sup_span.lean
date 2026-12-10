-- Prove2me | Theorems.hex_68.hex_29.Thm_GlobalTheory_CompanionTheory_PerfVB_exists_step_of_sup_span
-- name    : GlobalTheory.CompanionTheory.PerfVB.exists_step_of_sup_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:23:33.958075+00:00
-- url     : https://prove2.me/theorems/682900c7-8c24-5d86-bb1c-ff2e466b2600
-- title:
--   Perf VB: exists step of sup span
-- statement:
--   The Perf VB construction uses the exists step of sup span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftReductionZeroOfMaximal.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftReductionZeroOfMaximal.lean#L22-L33

import Mathlib
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_53.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftReductionZeroOfMaximal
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB

theorem GlobalTheory.CompanionTheory.PerfVB.exists_step_of_sup_span {A : Type} [CommRing A] (K I : Ideal A) (S : Finset A)
    (hS : K ⊔ Ideal.span (S : Set A) = I) (hne : K ≠ I) :
    ∃ (J : Ideal A) (t : A), K ≤ J ∧ J ≠ I ∧ J ⊔ Ideal.span {t} = I := by sorry
