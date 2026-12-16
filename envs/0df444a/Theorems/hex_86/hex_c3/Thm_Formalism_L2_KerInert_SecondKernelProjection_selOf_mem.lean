-- Prove2me | Theorems.hex_86.hex_c3.Thm_Formalism_L2_KerInert_SecondKernelProjection_selOf_mem
-- name    : Formalism.L2.KerInert.SecondKernelProjection.selOf_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:52:20.175188+00:00
-- url     : https://prove2.me/theorems/86c37a5a-dcc1-5555-a0c4-4bde6d50322e
-- title:
--   Second Kernel Projection: sel Of mem
-- statement:
--   The Second Kernel Projection construction uses the sel Of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L24-L28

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

theorem Formalism.L2.KerInert.SecondKernelProjection.selOf_mem (R : Submodule K (A × B)) (a : A) (ha : a ∈ R.map (LinearMap.fst K A B)) : (a, selOf R a) ∈ R := by sorry
