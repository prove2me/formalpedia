-- Prove2me | Theorems.hex_6f.hex_70.Thm_Formalism_L2_KerInert_PullbackComparison_RP_comp
-- name    : Formalism.L2.KerInert.PullbackComparison.RP_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:42:48.207035+00:00
-- url     : https://prove2.me/theorems/6f7080d3-44f6-5547-9f2c-c304b19a3244
-- title:
--   Pullback Comparison: RP comp
-- statement:
--   The Pullback Comparison construction uses the RP comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L157-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L157-L175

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

theorem Formalism.L2.KerInert.PullbackComparison.RP_comp (H : VC D N N' → ℂ) (hH : AnalyticOnNhd ℂ H Set.univ)
    (A : VC D N N' →L[ℂ] VC D N N') (n : ℕ) :
    RP D (H ∘ A) n = aeval (fun s => ∑ k, cz D (A (coordV D k)) s • X k) (RP D H n) := by sorry
