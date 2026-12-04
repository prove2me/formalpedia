-- Prove2me | Theorems.hex_c7.hex_ba.Thm_Formalism_L2_KerInert_change_of_parameters_const_scale
-- name    : Formalism.L2.KerInert.change_of_parameters_const_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:05:34.708565+00:00
-- url     : https://prove2.me/theorems/c7ba105d-d2af-5c7f-adda-6f5a77aaca5b
-- title:
--   Ker Inert: change of parameters const scale
-- statement:
--   The Ker Inert construction uses the change of parameters const scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMReadS.lean#L12-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMReadS.lean#L12-L122

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
import Definitions.hex_9c.hex_8d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMReadS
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
open ParameterChangeLemmas IntegralOrthonormalChange

theorem Formalism.L2.KerInert.change_of_parameters_const_scale : ReadChangeS := by sorry
