-- Prove2me | Theorems.hex_c0.hex_75.Thm_Formalism_L2_KerInert_MMOnb_tE_bmul_r
-- name    : Formalism.L2.KerInert.MMOnb.tE_bmul_r
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:27.643778+00:00
-- url     : https://prove2.me/theorems/c075d824-af39-513f-a58f-7f5900915c29
-- title:
--   MMOnb: t E bmul r
-- statement:
--   The MMOnb construction uses the t E bmul r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L1032-L1035
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L1032-L1035

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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

theorem Formalism.L2.KerInert.MMOnb.tE_bmul_r (D : D7) (y z : D.host.E) :
    ((Algebra.trace D.host.K D.host.E (y * D.host.conj (D.host.sqd * z)) : D.host.K) : D.host.E) =
      D.host.conj (D.host.sqd) * (Algebra.trace D.host.K D.host.E (y * D.host.conj z) : D.host.E) := by sorry
