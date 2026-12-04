-- Prove2me | Theorems.hex_54.hex_81.Thm_Formalism_L2_KerInert_MMOnb_loop
-- name    : Formalism.L2.KerInert.MMOnb.loop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:18:51.746879+00:00
-- url     : https://prove2.me/theorems/548187e9-1440-50c0-a4cf-9a8d240fd82e
-- title:
--   MMOnb: loop
-- statement:
--   The MMOnb construction uses the loop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L479-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L479-L508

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

theorem Formalism.L2.KerInert.MMOnb.loop (hU : UnitVec) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hin : jacobiSym (-(D.host.d : ℤ)) p = -1) :
    ∀ k, k ≤ Module.finrank D.host.K D.host.E → ∃ e : Fin k → D.host.E, Good (D := D) p e := by sorry
