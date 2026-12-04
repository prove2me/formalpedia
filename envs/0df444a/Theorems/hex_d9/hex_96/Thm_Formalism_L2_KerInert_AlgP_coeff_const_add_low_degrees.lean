-- Prove2me | Theorems.hex_d9.hex_96.Thm_Formalism_L2_KerInert_AlgP_coeff_const_add_low_degrees
-- name    : Formalism.L2.KerInert.AlgP.coeff_const_add_low_degrees
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:12.785383+00:00
-- url     : https://prove2.me/theorems/d9961073-43cc-50d0-a76a-79b408bd4139
-- title:
--   Alg P: coeff const add low degrees
-- statement:
--   The Alg P construction uses the coeff const add low degrees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L155-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L155-L159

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

theorem Formalism.L2.KerInert.AlgP.coeff_const_add_low_degrees (c : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.coeff 0 (PowerSeries.C c + f) = c + PowerSeries.coeff 0 f ∧
    PowerSeries.coeff 1 (PowerSeries.C c + f) = PowerSeries.coeff 1 f ∧
    PowerSeries.coeff 2 (PowerSeries.C c + f) = PowerSeries.coeff 2 f := by sorry
