-- Prove2me | Theorems.hex_4a.hex_5f.Thm_GlobalTheory_T_derivation_commutes_with_trace
-- name    : GlobalTheory.T.derivation_commutes_with_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:16:40.746374+00:00
-- url     : https://prove2.me/theorems/4a5f8a7b-bb99-46f4-925d-78d07de20b75
-- title:
--   T: derivation commutes with trace
-- statement:
--   The T construction uses the derivation commutes with trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivationCommutesWithTraceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivationCommutesWithTraceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_26.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivationCommutesWithTrace
import Mathlib
import Definitions.hex_7c.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivationCommutesWithTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.derivation_commutes_with_trace : ∀ (K F L : Type) [Field K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [FiniteDimensional F L] (D : Derivation K L L) (D0 : Derivation K F F), (∀ x : F, D (algebraMap F L x) = algebraMap F L (D0 x)) → ∀ y : L, algebraMap F L (D0 (Algebra.trace F L y)) = algebraMap F L (Algebra.trace F L (D y)) := by sorry
