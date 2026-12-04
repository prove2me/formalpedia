-- Prove2me | Theorems.hex_c9.hex_9c.Thm_Formalism_L2_KerInert_AlgP_kv
-- name    : Formalism.L2.KerInert.AlgP.kv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:04.908497+00:00
-- url     : https://prove2.me/theorems/c99c9582-d381-56ed-9f7a-5100ebb125ab
-- title:
--   Alg P: kv
-- statement:
--   The Alg P construction uses the kv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L445-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L445-L504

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

theorem Formalism.L2.KerInert.AlgP.kv (L : PeriodPair) (hg2 : L.g₂ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (hg3 : L.g₃ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (u : ℂ)
    (hu : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * u ∈ L.lattice) (hu' : u ∉ L.lattice) :
    opU L u (sgStar L) 0 ∈ Formalism.MainNotions.TaylorLogMetric.Qbar ∧ deriv (opU L u (sgStar L)) 0 ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by sorry
