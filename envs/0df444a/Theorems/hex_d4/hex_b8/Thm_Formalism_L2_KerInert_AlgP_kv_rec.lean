-- Prove2me | Theorems.hex_d4.hex_b8.Thm_Formalism_L2_KerInert_AlgP_kv_rec
-- name    : Formalism.L2.KerInert.AlgP.kv_rec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:35.187045+00:00
-- url     : https://prove2.me/theorems/d4b8bba6-75e7-5a4a-9454-b7278fe6fd05
-- title:
--   Alg P: kv rec
-- statement:
--   The Alg P construction uses the kv rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L280-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L280-L392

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

theorem Formalism.L2.KerInert.AlgP.kv_rec (L : PeriodPair) (hg2 : L.g₂ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (hg3 : L.g₃ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (Q : ℂ) (N : ℕ)
    (hN3 : 3 ≤ N) (hNQ : (N : ℂ) * Q ∈ L.lattice) (hmin : ∀ m : ℕ, 0 < m → m < N → (m : ℂ) * Q ∉ L.lattice) :
    ∀ m : ℕ, m + 3 ≤ N → ∀ j ∈ ({m + 1, m + 2} : Finset ℕ),
      ∃ a ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, a ≠ 0 ∧
        opU L ((j : ℂ) * Q) (sgStar L) 0 = a * opU L Q (sgStar L) 0 ^ (j ^ 2) ∧
        ∃ b ∈ Formalism.MainNotions.TaylorLogMetric.Qbar, deriv (opU L ((j : ℂ) * Q) (sgStar L)) 0 = opU L ((j : ℂ) * Q) (sgStar L) 0 *
          ((j : ℂ) * (deriv (opU L Q (sgStar L)) 0 / opU L Q (sgStar L) 0) + b) := by sorry
