-- Prove2me | Theorems.hex_a5.hex_47.Thm_Formalism_L2_KerInert_PullbackComparison_lamC_alg
-- name    : Formalism.L2.KerInert.PullbackComparison.lamC_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:46:45.364093+00:00
-- url     : https://prove2.me/theorems/a54730d1-3fa2-5edb-9b24-c1ad82d59a0c
-- title:
--   Pullback Comparison: lam C alg
-- statement:
--   The Pullback Comparison construction uses the lam C alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L202-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L202-L206

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.lamC_alg {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (q : Qbar) :
    lamC lam (algebraMap Qbar ℂ q) = lam q := by sorry
