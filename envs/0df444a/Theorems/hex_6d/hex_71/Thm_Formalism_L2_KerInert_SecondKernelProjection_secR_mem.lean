-- Prove2me | Theorems.hex_6d.hex_71.Thm_Formalism_L2_KerInert_SecondKernelProjection_secR_mem
-- name    : Formalism.L2.KerInert.SecondKernelProjection.secR_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:05:41.110409+00:00
-- url     : https://prove2.me/theorems/6d7154ed-06cc-54f9-b786-df15ac8cf812
-- title:
--   Second Kernel Projection: sec R mem
-- statement:
--   The Second Kernel Projection construction uses the sec R mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L13-L22

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelProjection
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
variable {K A B : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

theorem Formalism.L2.KerInert.SecondKernelProjection.secR_mem (R : Submodule K (A × B)) (a : R.map (LinearMap.fst K A B)) : ((a : A), secR R a) ∈ R := by sorry
