-- Prove2me | Theorems.hex_cd.hex_74.Thm_Formalism_L2_KerInert_SecondKernelSharpWeights_sharp_forms_at_inert
-- name    : Formalism.L2.KerInert.SecondKernelSharpWeights.sharp_forms_at_inert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:33:56.850679+00:00
-- url     : https://prove2.me/theorems/cd744441-83d5-5892-988c-ff36d141aec6
-- title:
--   Second Kernel Sharp Weights: sharp forms at inert
-- statement:
--   The Second Kernel Sharp Weights construction uses the sharp forms at inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelSharpWeights.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelSharpWeights.lean#L12-L18

import Definitions.hex_e8.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSharp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_cd.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelSharpWeights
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelSharpWeights
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances

theorem Formalism.L2.KerInert.SecondKernelSharpWeights.sharp_forms_at_inert : FormsSharpAtOf := by sorry
