-- Prove2me | Theorems.hex_b9.hex_e5.Thm_Formalism_HermitianLattices_GL2PrimeSums_gl2a5_out_one
-- name    : Formalism.HermitianLattices.GL2PrimeSums.gl2a5_out_one
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:03:02.740973+00:00
-- url     : https://prove2.me/theorems/b9e5e50b-d740-40cb-bc8d-2f3b0adfb06b
-- title:
--   GL2 Prime Sums: gl2a5 out one
-- statement:
--   The GL2 Prime Sums construction uses the gl2a5 out one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/SmallPrimeFactorSumBound.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/SmallPrimeFactorSumBound.lean#L61-L73

import Mathlib
import Definitions.hex_28.hex_9d.Def_Formalism_GL3MeanSquares_SmoothedRemainderRealIntegralFormula
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.GL2PrimeSums

theorem Formalism.HermitianLattices.GL2PrimeSums.gl2a5_out_one (m₀ : ℕ) {n : ℕ} (hn : IsPrimePow n) (h1 : outPart m₀ n = 1) :
    n.minFac ∣ m₀ ∨ ∃ m, n = m ^ 2 := by sorry
