-- Prove2me | Theorems.hex_8e.hex_23.Thm_Formalism_L2_KerInert_KernelStabilizer_stabilizer_all_instances
-- name    : Formalism.L2.KerInert.KernelStabilizer.stabilizer_all_instances
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:47:06.948487+00:00
-- url     : https://prove2.me/theorems/8e23b6cc-0758-5341-975c-01afbaf96feb
-- title:
--   Kernel Stabilizer: stabilizer all instances
-- statement:
--   The Kernel Stabilizer construction uses the stabilizer all instances property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/KernelStabilizer.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/KernelStabilizer.lean#L86-L91

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_1b.hex_d6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KernelStabilizer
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.KernelStabilizer
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.KerInert.SecondKernelInstances

theorem Formalism.L2.KerInert.KernelStabilizer.stabilizer_all_instances : TieStabAllInst := by sorry
