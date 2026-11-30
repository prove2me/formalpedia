-- Prove2me | Theorems.hex_70.hex_c3.Thm_GlobalTheory_CompanionTheory_RootsUpToUnits_subsingleton_of_mul_eq_one
-- name    : GlobalTheory.CompanionTheory.RootsUpToUnits.subsingleton_of_mul_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:34.337332+00:00
-- url     : https://prove2.me/theorems/70c32f72-cbab-5f93-914b-b64c047258dd
-- title:
--   Roots Up To Units: subsingleton of mul eq one
-- statement:
--   The Roots Up To Units construction uses the subsingleton of mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolynomialRootsOfClosedQuotient.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolynomialRootsOfClosedQuotient.lean#L8-L12

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_2d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialRootsOfClosedQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsUpToUnits

theorem GlobalTheory.CompanionTheory.RootsUpToUnits.subsingleton_of_mul_eq_one {S : Type} [CommRing S] {ϖ c : S}
    (hJ : ϖ ∈ (⊥ : Ideal S).jacobson) (h : ϖ * c = 1) : Subsingleton S := by sorry
