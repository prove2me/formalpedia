-- Prove2me | Theorems.hex_cc.hex_82.Thm_Formalism_L2_KerInert_AlgP_semiChar_mem
-- name    : Formalism.L2.KerInert.AlgP.semiChar_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:41:18.561678+00:00
-- url     : https://prove2.me/theorems/cc826cc9-3c38-57fd-87b4-f39dda149fc2
-- title:
--   Alg P: semi Char mem
-- statement:
--   The Alg P construction uses the semi Char mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L26-L30

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F

theorem Formalism.L2.KerInert.AlgP.semiChar_mem (L : PeriodPair) (ω : ℂ) : semiChar L ω ∈ Formalism.MainNotions.TaylorLogMetric.Qbar ∧ semiChar L ω ≠ 0 := by sorry
