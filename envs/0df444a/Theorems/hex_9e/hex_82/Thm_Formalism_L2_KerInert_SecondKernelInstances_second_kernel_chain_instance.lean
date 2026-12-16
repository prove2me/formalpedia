-- Prove2me | Theorems.hex_9e.hex_82.Thm_Formalism_L2_KerInert_SecondKernelInstances_second_kernel_chain_instance
-- name    : Formalism.L2.KerInert.SecondKernelInstances.second_kernel_chain_instance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:36.056919+00:00
-- url     : https://prove2.me/theorems/9e82e330-0af7-58e8-b325-a8d3102fcf48
-- title:
--   Second Kernel Instances: second kernel chain instance
-- statement:
--   The Second Kernel Instances construction uses the second kernel chain instance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelInstances.lean#L134-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelInstances.lean#L134-L144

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

theorem Formalism.L2.KerInert.SecondKernelInstances.second_kernel_chain_instance : SecondKernelSingleLevel := by sorry
