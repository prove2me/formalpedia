-- Prove2me | Theorems.hex_a2.hex_b2.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_natLog_le_logb
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.natLog_le_logb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:10:56.530852+00:00
-- url     : https://prove2.me/theorems/a2b20333-54ed-5144-8328-08c7df962def
-- title:
--   Window Sums: nat Log le logb
-- statement:
--   The Window Sums construction uses the nat Log le logb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/DividedPowerCoeffValuation.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/DividedPowerCoeffValuation.lean#L11-L15

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_d9.hex_cd.Def_Formalism_PadicSubsetSums_StableGradedCounts_PadicValCardGL
import Definitions.hex_57.hex_4a.Def_Formalism_PadicSubsetSums_StableGradedCounts_DividedPowerCoeffValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Polynomial TensorProduct

theorem Formalism.IrreducibleCountingLemmas.WindowSums.natLog_le_logb (l n : ℕ) (hl : 2 ≤ l) (hn : 1 ≤ n) : (Nat.log l n : ℝ) ≤ Real.logb l n := by sorry
