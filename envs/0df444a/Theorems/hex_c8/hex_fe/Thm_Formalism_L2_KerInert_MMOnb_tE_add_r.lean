-- Prove2me | Theorems.hex_c8.hex_fe.Thm_Formalism_L2_KerInert_MMOnb_tE_add_r
-- name    : Formalism.L2.KerInert.MMOnb.tE_add_r
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:18.658805+00:00
-- url     : https://prove2.me/theorems/c8fe00f9-14d4-56a9-be0b-42b5ccb4f6ba
-- title:
--   MMOnb: t E add r
-- statement:
--   The MMOnb construction uses the t E add r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L853-L857
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L853-L857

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
variable (D : D7)

theorem Formalism.L2.KerInert.MMOnb.tE_add_r (y z z' : D.host.E) :
    ((Algebra.trace D.host.K D.host.E (y * D.host.conj (z + z')) : D.host.K) : D.host.E) =
      (Algebra.trace D.host.K D.host.E (y * D.host.conj z) : D.host.E) +
        (Algebra.trace D.host.K D.host.E (y * D.host.conj z') : D.host.E) := by sorry
