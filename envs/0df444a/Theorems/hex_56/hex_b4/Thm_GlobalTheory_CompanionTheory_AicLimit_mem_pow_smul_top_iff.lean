-- Prove2me | Theorems.hex_56.hex_b4.Thm_GlobalTheory_CompanionTheory_AicLimit_mem_pow_smul_top_iff
-- name    : GlobalTheory.CompanionTheory.AicLimit.mem_pow_smul_top_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:29.045757+00:00
-- url     : https://prove2.me/theorems/56b401c1-cdc3-5d3b-b966-d9e449c53d1a
-- title:
--   Aic Limit: mem pow smul top iff
-- statement:
--   The Aic Limit construction uses the mem pow smul top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyIntegrallyClosedOfNewton.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyIntegrallyClosedOfNewton.lean#L8-L10

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_b6.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyIntegrallyClosedOfNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AicLimit

theorem GlobalTheory.CompanionTheory.AicLimit.mem_pow_smul_top_iff {S : Type} [CommRing S] (t y : S) (n : ℕ) :
    y ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule S S) ↔ t ^ n ∣ y := by sorry
