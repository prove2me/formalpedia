-- Prove2me | Theorems.hex_70.hex_98.Thm_GlobalTheory_CompanionTheory_PolySes_sh_single_succ
-- name    : GlobalTheory.CompanionTheory.PolySes.sh_single_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:07.25384+00:00
-- url     : https://prove2.me/theorems/70984e56-ceb3-5ec8-beb0-b50a67acbf94
-- title:
--   Poly Ses: sh single succ
-- statement:
--   The Poly Ses construction uses the sh single succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L42-L44

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}

theorem GlobalTheory.CompanionTheory.PolySes.sh_single_succ {M : Type} [AddCommMonoid M] (n : ℕ) (y : M) :
    sh (Finsupp.single (n + 1) y) = Finsupp.single n y := by sorry
