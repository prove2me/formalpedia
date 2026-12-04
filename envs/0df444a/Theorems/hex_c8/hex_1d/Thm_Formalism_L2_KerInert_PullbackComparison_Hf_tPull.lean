-- Prove2me | Theorems.hex_c8.hex_1d.Thm_Formalism_L2_KerInert_PullbackComparison_Hf_tPull
-- name    : Formalism.L2.KerInert.PullbackComparison.Hf_tPull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:18.975977+00:00
-- url     : https://prove2.me/theorems/c81dc5fe-7c81-5c04-bdd0-b0388bcdc530
-- title:
--   Pullback Comparison: Hf t Pull
-- statement:
--   The Pullback Comparison construction uses the Hf t Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L421-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L421-L433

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

theorem Formalism.L2.KerInert.PullbackComparison.Hf_tPull (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (γ' : Matrix (Fin N') (Fin N') D.host.E) (hγ : γ * star γ = 1) (hγ' : γ' * star γ' = 1) (z w : VC D N N') :
    Formalism.MainNotions.TaylorLogMetric.Hf D (tor0 D cc δ) (tPull D (tor0 D cc δ) γ γ' z) (tPull D (tor0 D cc δ) γ γ' w) =
      Formalism.MainNotions.TaylorLogMetric.Hf D (tor0 D cc δ) z w := by sorry
