-- Prove2me | Theorems.hex_ca.hex_1e.Thm_Formalism_L2_KerInert_PullbackComparison_tPull_entry_mem
-- name    : Formalism.L2.KerInert.PullbackComparison.tPull_entry_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:14.125302+00:00
-- url     : https://prove2.me/theorems/ca1e6828-4452-5369-8190-e7379e12ae42
-- title:
--   Pullback Comparison: t Pull entry mem
-- statement:
--   The Pullback Comparison construction uses the t Pull entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L394-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L394-L408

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
variable {D}

theorem Formalism.L2.KerInert.PullbackComparison.tPull_entry_mem (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (γ' : Matrix (Fin N') (Fin N') D.host.E) (s k : D.what₂.Tau × Fin N' × Fin N) :
    cz D (tPullL cc δ γ γ' (coordV D k)) s ∈ Qbar := by sorry
