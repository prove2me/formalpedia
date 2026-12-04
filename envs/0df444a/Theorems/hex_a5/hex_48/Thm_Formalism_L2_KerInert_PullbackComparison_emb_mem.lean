-- Prove2me | Theorems.hex_a5.hex_48.Thm_Formalism_L2_KerInert_PullbackComparison_emb_mem
-- name    : Formalism.L2.KerInert.PullbackComparison.emb_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:26.177706+00:00
-- url     : https://prove2.me/theorems/a5480e06-2196-5af9-9f74-afe8590ec1d2
-- title:
--   Pullback Comparison: emb mem
-- statement:
--   The Pullback Comparison construction uses the emb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L330-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L330-L331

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.L2.KerInert.PullbackComparison.emb_mem (φ : D.host.E →+* ℂ) (x : D.host.E) : φ x ∈ Qbar := by sorry
