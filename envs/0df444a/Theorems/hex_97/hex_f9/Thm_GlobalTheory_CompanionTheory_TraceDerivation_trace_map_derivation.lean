-- Prove2me | Theorems.hex_97.hex_f9.Thm_GlobalTheory_CompanionTheory_TraceDerivation_trace_map_derivation
-- name    : GlobalTheory.CompanionTheory.TraceDerivation.trace_map_derivation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:21:58.206997+00:00
-- url     : https://prove2.me/theorems/97f9cb15-d77c-437c-9db9-1467a1b337b0
-- title:
--   Trace Derivation: trace map derivation
-- statement:
--   The Trace Derivation construction uses the trace map derivation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivationCommutesWithTrace.lean#L7-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivationCommutesWithTrace.lean#L7-L69

import Mathlib
import Definitions.hex_26.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivationCommutesWithTrace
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceDerivation

theorem GlobalTheory.CompanionTheory.TraceDerivation.trace_map_derivation : ∀ (K F L : Type) [Field K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [FiniteDimensional F L]
    (D : Derivation K L L) (D0 : Derivation K F F),
    (∀ x : F, D (algebraMap F L x) = algebraMap F L (D0 x)) →
    ∀ y : L, algebraMap F L (D0 (Algebra.trace F L y)) =
      algebraMap F L (Algebra.trace F L (D y)) := by sorry
