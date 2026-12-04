-- Prove2me | Theorems.hex_5b.hex_0b.Thm_Formalism_L2_KerInert_pullback_fact
-- name    : Formalism.L2.KerInert.pullback_fact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:14.159515+00:00
-- url     : https://prove2.me/theorems/5b0b7b76-91b5-5edc-9788-4dfc587ff30c
-- title:
--   Ker Inert: pullback fact
-- statement:
--   The Ker Inert construction uses the pullback fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L652-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L652-L681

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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.KerInert.pullback_fact : PullFact := by sorry
