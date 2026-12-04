-- Prove2me | Theorems.hex_75.hex_a0.Thm_Formalism_L2_KerInert_AlgP_altE_mul_nat
-- name    : Formalism.L2.KerInert.AlgP.altE_mul_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:54.595299+00:00
-- url     : https://prove2.me/theorems/75a05686-c64f-5bb0-a620-ea71d675cf6d
-- title:
--   Alg P: alt E mul nat
-- statement:
--   The Alg P construction uses the alt E mul nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L43-L46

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

theorem Formalism.L2.KerInert.AlgP.altE_mul_nat (L : PeriodPair) (N : ℕ) (x y : ℂ) : altE L x ((N : ℂ) * y) = (N : ℝ) * altE L x y := by sorry
