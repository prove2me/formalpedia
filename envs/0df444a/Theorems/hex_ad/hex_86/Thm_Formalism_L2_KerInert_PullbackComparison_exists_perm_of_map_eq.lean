-- Prove2me | Theorems.hex_ad.hex_86.Thm_Formalism_L2_KerInert_PullbackComparison_exists_perm_of_map_eq
-- name    : Formalism.L2.KerInert.PullbackComparison.exists_perm_of_map_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:48:06.759371+00:00
-- url     : https://prove2.me/theorems/ad868b14-9323-58f2-8b6c-9d5ddf78c116
-- title:
--   Pullback Comparison: exists perm of map eq
-- statement:
--   The Pullback Comparison construction uses the exists perm of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L34-L50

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.exists_perm_of_map_eq {β : Type*} {m : ℕ} (g g' : Fin m → β)
    (h : Multiset.map g Finset.univ.val = Multiset.map g' Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j, g (σ j) = g' j := by sorry
