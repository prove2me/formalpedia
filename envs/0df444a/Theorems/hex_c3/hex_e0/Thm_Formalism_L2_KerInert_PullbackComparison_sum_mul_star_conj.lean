-- Prove2me | Theorems.hex_c3.hex_e0.Thm_Formalism_L2_KerInert_PullbackComparison_sum_mul_star_conj
-- name    : Formalism.L2.KerInert.PullbackComparison.sum_mul_star_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:42.973158+00:00
-- url     : https://prove2.me/theorems/c3e049d2-3f3b-55aa-b712-a26c3a71e5f5
-- title:
--   Pullback Comparison: sum mul star conj
-- statement:
--   The Pullback Comparison construction uses the sum mul star conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L333-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L333-L345

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.L2.KerInert.PullbackComparison.sum_mul_star_conj {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (g : Matrix (Fin n) (Fin n) R) (g' : Matrix (Fin m) (Fin m) R) (hg : g * g.conjTranspose = 1)
    (hg' : g' * g'.conjTranspose = 1) (x y : Matrix (Fin m) (Fin n) R) :
    ∑ i, ∑ j, (g'.conjTranspose * x * g) i j * star ((g'.conjTranspose * y * g) i j) =
      ∑ i, ∑ j, x i j * star (y i j) := by sorry
