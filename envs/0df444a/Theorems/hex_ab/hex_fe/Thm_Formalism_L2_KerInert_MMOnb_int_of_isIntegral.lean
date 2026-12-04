-- Prove2me | Theorems.hex_ab.hex_fe.Thm_Formalism_L2_KerInert_MMOnb_int_of_isIntegral
-- name    : Formalism.L2.KerInert.MMOnb.int_of_isIntegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:23:13.223833+00:00
-- url     : https://prove2.me/theorems/abfe6cb5-a95d-5d57-bab3-d2076bdc3100
-- title:
--   MMOnb: int of is Integral
-- statement:
--   The MMOnb construction uses the int of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L736-L743
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L736-L743

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits

theorem Formalism.L2.KerInert.MMOnb.int_of_isIntegral (D : D7) (r : ℚ) (h : IsIntegral ℤ ((r : D.host.E))) : ∃ z : ℤ, r = z := by sorry
