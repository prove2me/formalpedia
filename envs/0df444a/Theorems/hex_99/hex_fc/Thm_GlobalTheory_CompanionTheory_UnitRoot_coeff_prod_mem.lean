-- Prove2me | Theorems.hex_99.hex_fc.Thm_GlobalTheory_CompanionTheory_UnitRoot_coeff_prod_mem
-- name    : GlobalTheory.CompanionTheory.UnitRoot.coeff_prod_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:52:57.082917+00:00
-- url     : https://prove2.me/theorems/99fcac22-54c4-5b76-b019-67498ec1ebbf
-- title:
--   Unit Root: coeff prod mem
-- statement:
--   The Unit Root construction uses the coeff prod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyClosedUnitCoefficientRoot.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyClosedUnitCoefficientRoot.lean#L10-L27

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_e3.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedPolynomialSplitsStatement
import Definitions.hex_8b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedUnitCoefficientRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitRoot
open Polynomial

theorem GlobalTheory.CompanionTheory.UnitRoot.coeff_prod_mem {S : Type} [CommRing S] (m : Ideal S) (s : Multiset S)
    (h : ∀ b ∈ s, b ∈ m) :
    ∀ k < Multiset.card s, ((s.map fun b => (X : S[X]) - C b).prod).coeff k ∈ m := by sorry
