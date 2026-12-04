-- Prove2me | Theorems.hex_94.hex_cc.Thm_Formalism_L2_KerInert_PullbackComparison_toMultiset_ak
-- name    : Formalism.L2.KerInert.PullbackComparison.toMultiset_ak
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:37.466089+00:00
-- url     : https://prove2.me/theorems/94cc4c97-a6cc-5b90-b9c2-42351ff4f930
-- title:
--   Pullback Comparison: to Multiset ak
-- statement:
--   The Pullback Comparison construction uses the to Multiset ak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L81-L88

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

theorem Formalism.L2.KerInert.PullbackComparison.toMultiset_ak {m : ℕ} (κ : Fin m → D.what₂.Tau × Fin N' × Fin N) :
    Finsupp.toMultiset (ak D κ) = Multiset.map κ Finset.univ.val := by sorry
