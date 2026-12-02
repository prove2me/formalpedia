-- Prove2me | Theorems.hex_ba.hex_00.Thm_GlobalTheory_CompanionTheory_PlogMul_eval_logPoly_zero
-- name    : GlobalTheory.CompanionTheory.PlogMul.eval_logPoly_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:39:41.442013+00:00
-- url     : https://prove2.me/theorems/ba007e9c-bd74-55d0-a71d-a3ecb18abfcd
-- title:
--   Plog Mul: eval log Poly zero
-- statement:
--   The Plog Mul construction uses the eval log Poly zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedLogMultiplicative.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedLogMultiplicative.lean#L40-L41

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlogMul
open Polynomial
variable {B : Type} [CommRing B]

theorem GlobalTheory.CompanionTheory.PlogMul.eval_logPoly_zero (c : ℕ → B) (s : ℕ) : (logPoly c s).eval 0 = 0 := by sorry
