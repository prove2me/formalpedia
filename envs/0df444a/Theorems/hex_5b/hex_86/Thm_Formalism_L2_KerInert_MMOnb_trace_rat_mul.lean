-- Prove2me | Theorems.hex_5b.hex_86.Thm_Formalism_L2_KerInert_MMOnb_trace_rat_mul
-- name    : Formalism.L2.KerInert.MMOnb.trace_rat_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:53.921759+00:00
-- url     : https://prove2.me/theorems/5b86165b-e9f7-5d6e-9f05-a8d34a2e35eb
-- title:
--   MMOnb: trace rat mul
-- statement:
--   The MMOnb construction uses the trace rat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L806-L808
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L806-L808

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

theorem Formalism.L2.KerInert.MMOnb.trace_rat_mul (D : D7) (r : ℚ) (z : D.host.E) :
    Algebra.trace D.host.K D.host.E ((r : D.host.E) * z) = (r : D.host.K) * Algebra.trace D.host.K D.host.E z := by sorry
