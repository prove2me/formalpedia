-- Prove2me | Theorems.hex_5e.hex_90.Thm_GlobalTheory_T_absolutely_closed_unit_coefficient_root
-- name    : GlobalTheory.T.absolutely_closed_unit_coefficient_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:56:37.157175+00:00
-- url     : https://prove2.me/theorems/5e90a2b0-8412-55c6-94d8-cb32b0532845
-- title:
--   T: absolutely closed unit coefficient root
-- statement:
--   The T construction uses the absolutely closed unit coefficient root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyClosedUnitCoefficientRootStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyClosedUnitCoefficientRootStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedUnitCoefficientRoot
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_7e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedUnitCoefficientRootStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absolutely_closed_unit_coefficient_root : ∀ {S : Type} [CommRing S] , Aic S → (∀ a b : S, IsUnit (a + b) → IsUnit a ∨ IsUnit b) → ∀ (Q : Polynomial S) (i : ℕ), Q.coeff 0 = 1 → 0 < i → IsUnit (Q.coeff i) → ∃ y, Q.eval y = 0 := by sorry
