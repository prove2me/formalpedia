-- Prove2me | Theorems.hex_9d.hex_a8.Thm_Formalism_L2_KerInert_PullbackComparison_cz_apply
-- name    : Formalism.L2.KerInert.PullbackComparison.cz_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:47:57.909419+00:00
-- url     : https://prove2.me/theorems/9da8f302-f138-5d0c-a98a-a9bc83ea31d4
-- title:
--   Pullback Comparison: cz apply
-- statement:
--   The Pullback Comparison construction uses the cz apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L470-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L470-L475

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.KerInert.PullbackComparison.cz_apply {N N' : ℕ} (A : VC D N N' →L[ℂ] VC D N N') (z : VC D N N') (s : D.what₂.Tau × Fin N' × Fin N) :
    cz D (A z) s = ∑ k, cz D (A (coordV D k)) s * cz D z k := by sorry
