-- Prove2me | Theorems.hex_51.hex_fb.Thm_Formalism_L2_KerInert_MMOnb_orth_symm
-- name    : Formalism.L2.KerInert.MMOnb.orth_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:24:00.025986+00:00
-- url     : https://prove2.me/theorems/51fbfd47-04f5-51fc-82eb-1a8e70dc0a2b
-- title:
--   MMOnb: orth symm
-- statement:
--   The MMOnb construction uses the orth symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L473-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L473-L477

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

theorem Formalism.L2.KerInert.MMOnb.orth_symm {x y : D.host.E} (h : Algebra.trace D.host.K D.host.E (x * D.host.conj y) = 0) :
    Algebra.trace D.host.K D.host.E (y * D.host.conj x) = 0 := by sorry
