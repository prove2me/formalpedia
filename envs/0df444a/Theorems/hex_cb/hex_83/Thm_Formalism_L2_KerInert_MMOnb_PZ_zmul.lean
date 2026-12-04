-- Prove2me | Theorems.hex_cb.hex_83.Thm_Formalism_L2_KerInert_MMOnb_PZ_zmul
-- name    : Formalism.L2.KerInert.MMOnb.PZ_zmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:26:02.606488+00:00
-- url     : https://prove2.me/theorems/cb837701-30ba-54fa-9edc-a27c4b8ff233
-- title:
--   MMOnb: PZ zmul
-- statement:
--   The MMOnb construction uses the PZ zmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L662-L664
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L662-L664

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
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.L2.KerInert.MMOnb.PZ_zmul (m : ℤ) {r : ℚ} (h : PZ p r) : PZ p (m * r) := by sorry
