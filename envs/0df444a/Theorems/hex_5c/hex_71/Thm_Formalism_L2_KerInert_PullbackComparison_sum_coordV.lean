-- Prove2me | Theorems.hex_5c.hex_71.Thm_Formalism_L2_KerInert_PullbackComparison_sum_coordV
-- name    : Formalism.L2.KerInert.PullbackComparison.sum_coordV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:18.808482+00:00
-- url     : https://prove2.me/theorems/5c711eb8-29dd-5424-8354-61b3219ec185
-- title:
--   Pullback Comparison: sum coord V
-- statement:
--   The Pullback Comparison construction uses the sum coord V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L13-L22

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.sum_coordV (z : VC D N N') : ∑ k, cz D z k • coordV D k = z := by sorry
