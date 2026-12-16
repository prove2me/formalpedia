-- Prove2me | Theorems.hex_62.hex_e5.Thm_Formalism_L2_KerInert_SecondKernelInstances_admissible_third_instance
-- name    : Formalism.L2.KerInert.SecondKernelInstances.admissible_third_instance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:21.719318+00:00
-- url     : https://prove2.me/theorems/62e531e9-b8f3-5b7b-8f30-b853ba8f601e
-- title:
--   Second Kernel Instances: admissible third instance
-- statement:
--   The Second Kernel Instances construction uses the admissible third instance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelInstances.lean#L128-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelInstances.lean#L128-L132

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Definitions.hex_ea.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelInstances
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelInstances
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2

theorem Formalism.L2.KerInert.SecondKernelInstances.admissible_third_instance : Adm3bInst := by sorry
