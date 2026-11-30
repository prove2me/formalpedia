-- Prove2me | Theorems.hex_6e.hex_31.Thm_GlobalTheory_CompanionTheory_MonicSplit_monic_splits
-- name    : GlobalTheory.CompanionTheory.MonicSplit.monic_splits
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:12.597215+00:00
-- url     : https://prove2.me/theorems/6e312537-3749-516a-b540-d7d8425eb174
-- title:
--   Monic Split: monic splits
-- statement:
--   The Monic Split construction uses the monic splits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyClosedPolynomialSplits.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyClosedPolynomialSplits.lean#L35-L38

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_12.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedPolynomialSplits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MonicSplit
open Polynomial

theorem GlobalTheory.CompanionTheory.MonicSplit.monic_splits : ∀ {S : Type} [CommRing S], Aic S → ∀ P : Polynomial S, P.Monic →
    ∃ s : Multiset S, P = (s.map fun b => Polynomial.X - Polynomial.C b).prod := by sorry
