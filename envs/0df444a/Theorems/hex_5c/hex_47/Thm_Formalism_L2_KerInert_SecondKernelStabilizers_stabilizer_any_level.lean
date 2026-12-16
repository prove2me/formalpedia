-- Prove2me | Theorems.hex_5c.hex_47.Thm_Formalism_L2_KerInert_SecondKernelStabilizers_stabilizer_any_level
-- name    : Formalism.L2.KerInert.SecondKernelStabilizers.stabilizer_any_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:38.947+00:00
-- url     : https://prove2.me/theorems/5c475050-08cf-5c22-85f3-9681bcc13577
-- title:
--   Second Kernel Stabilizers: stabilizer any level
-- statement:
--   The Second Kernel Stabilizers construction uses the stabilizer any level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelStabilizers.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelStabilizers.lean#L46-L49

import Definitions.hex_1b.hex_d6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KernelStabilizer
import Definitions.hex_72.hex_fe.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsStabEq
import Definitions.hex_0b.hex_b4.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelStabilizers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.KernelStabilizer
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelStabilizers

theorem Formalism.L2.KerInert.SecondKernelStabilizers.stabilizer_any_level : TieStabAny := by sorry
