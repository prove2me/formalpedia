-- Prove2me | Theorems.hex_c3.hex_68.Thm_Formalism_L2_KerInert_ie_smooth
-- name    : Formalism.L2.KerInert.ie_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:15:15.152817+00:00
-- url     : https://prove2.me/theorems/c368b288-0fe3-5867-a6ac-b22c5c8808e0
-- title:
--   Ker Inert: ie smooth
-- statement:
--   The Ker Inert construction uses the ie smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L60-L61

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.KerInert.ie_smooth {G : VC D N N' → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (n : ℕ) : ContDiff ℂ n G := by sorry
