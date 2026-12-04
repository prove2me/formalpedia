-- Prove2me | Theorems.hex_51.hex_c4.Thm_Formalism_L2_KerInert_ie_atLog_comb
-- name    : Formalism.L2.KerInert.ie_atLog_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:43:06.212276+00:00
-- url     : https://prove2.me/theorems/51c43ae4-2d87-5109-84bf-db624b1d7fb8
-- title:
--   Ker Inert: ie at Log comb
-- statement:
--   The Ker Inert construction uses the ie at Log comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L30-L44

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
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
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {D : D7} {N N' r : ℕ} {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.ie_atLog_comb (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
    (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])
    (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (m : ℕ) (c : Fin m → ℂ_[p])
    (F : Fin m → MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    atLog D lam Λ C wq b (∑ k, algebraMap ℂ_[p] (MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) (c k) * F k) =
      ∑ k, c k • atLog D lam Λ C wq b (F k) := by sorry
