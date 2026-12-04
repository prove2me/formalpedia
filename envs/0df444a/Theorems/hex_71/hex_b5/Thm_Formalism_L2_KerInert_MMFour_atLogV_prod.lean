-- Prove2me | Theorems.hex_71.hex_b5.Thm_Formalism_L2_KerInert_MMFour_atLogV_prod
-- name    : Formalism.L2.KerInert.MMFour.atLogV_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:19:47.027834+00:00
-- url     : https://prove2.me/theorems/71b5294b-6773-557e-8719-a20d11466ed2
-- title:
--   MMFour: at Log V prod
-- statement:
--   The MMFour construction uses the at Log V prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L87-L90

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMFour
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC Formalism.L2.KerInert.IntTens
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
  (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])

theorem Formalism.L2.KerInert.MMFour.atLogV_prod {r NN NN' : ℕ} (v : Fin r → (D.what₂.Tau × Fin NN' × Fin NN → ℂ_[p]))
    (F : Fin n' → Fin n → MvPowerSeries (D.what₂.Tau × Fin NN' × Fin NN) ℂ_[p]) :
    atLogV D lam Λ C wq v (∏ I, ∏ J, F I J) = ∏ I, ∏ J, atLogV D lam Λ C wq v (F I J) := by sorry
