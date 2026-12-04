-- Prove2me | Theorems.hex_a7.hex_43.Thm_Formalism_L2_KerInert_AlgP_expAltE_mem
-- name    : Formalism.L2.KerInert.AlgP.expAltE_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:42:17.483156+00:00
-- url     : https://prove2.me/theorems/a743638d-1dcc-553f-89dc-ab986dbee8cb
-- title:
--   Alg P: exp Alt E mem
-- statement:
--   The Alg P construction uses the exp Alt E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L48-L56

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

theorem Formalism.L2.KerInert.AlgP.expAltE_mem (L : PeriodPair) (x y : ℂ) (N : ℕ) (hN : 0 < N) (h : ∃ k : ℤ, (N : ℝ) * altE L x y = k) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE L x y : ℂ)) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by sorry
