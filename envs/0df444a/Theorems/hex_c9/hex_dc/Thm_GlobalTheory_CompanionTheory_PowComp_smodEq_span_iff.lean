-- Prove2me | Theorems.hex_c9.hex_dc.Thm_GlobalTheory_CompanionTheory_PowComp_smodEq_span_iff
-- name    : GlobalTheory.CompanionTheory.PowComp.smodEq_span_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:24:49.21949+00:00
-- url     : https://prove2.me/theorems/c9dc0331-5366-53ed-8460-67df91bf79f4
-- title:
--   Pow Comp: smod Eq span iff
-- statement:
--   The Pow Comp construction uses the smod Eq span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationPowerIff.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationPowerIff.lean#L8-L10

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_91.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationPowerIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowComp

theorem GlobalTheory.CompanionTheory.PowComp.smodEq_span_iff {S : Type} [CommRing S] (a x y : S) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {a}) ^ n • ⊤ : Submodule S S)] ↔ a ^ n ∣ x - y := by sorry
