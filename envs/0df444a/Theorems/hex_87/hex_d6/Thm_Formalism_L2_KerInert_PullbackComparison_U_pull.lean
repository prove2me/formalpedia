-- Prove2me | Theorems.hex_87.hex_d6.Thm_Formalism_L2_KerInert_PullbackComparison_U_pull
-- name    : Formalism.L2.KerInert.PullbackComparison.U_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:42:43.213212+00:00
-- url     : https://prove2.me/theorems/87d6507d-fca7-532b-82c2-5be1504d716b
-- title:
--   Pullback Comparison: U pull
-- statement:
--   The Pullback Comparison construction uses the U pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L435-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L435-L443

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

theorem Formalism.L2.KerInert.PullbackComparison.U_pull (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (γ' : Matrix (Fin N') (Fin N') D.host.E) (hγ : γ * star γ = 1) (hγ' : γ' * star γ' = 1) (t : VC D N N')
    (G : VC D N N' → ℂ) :
    U D (tor0 D cc δ) t (pull D (tor0 D cc δ) γ γ' G) =
      U D (tor0 D cc δ) (tPull D (tor0 D cc δ) γ γ' t) G ∘ tPullL cc δ γ γ' := by sorry
