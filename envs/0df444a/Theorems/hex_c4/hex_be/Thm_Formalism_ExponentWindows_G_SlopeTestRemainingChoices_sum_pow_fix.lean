-- Prove2me | Theorems.hex_c4.hex_be.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_sum_pow_fix
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sum_pow_fix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:32:25.996855+00:00
-- url     : https://prove2.me/theorems/c4beb1ae-b65b-4276-8361-bd5f14015fdf
-- title:
--   Slope Test Remaining Choices: sum pow fix
-- statement:
--   The Slope Test Remaining Choices construction uses the sum pow fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L281-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L281-L290

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sum_pow_fix (T : Module.End LL W) (N : ℕ) (hT : T ^ N = 1) (v : W) :
    T (∑ k ∈ Finset.range N, (T ^ k) v) = ∑ k ∈ Finset.range N, (T ^ k) v := by sorry
