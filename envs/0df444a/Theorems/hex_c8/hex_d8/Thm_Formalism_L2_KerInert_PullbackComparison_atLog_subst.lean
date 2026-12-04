-- Prove2me | Theorems.hex_c8.hex_d8.Thm_Formalism_L2_KerInert_PullbackComparison_atLog_subst
-- name    : Formalism.L2.KerInert.PullbackComparison.atLog_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:43:16.808535+00:00
-- url     : https://prove2.me/theorems/c8d8290b-999c-5031-b8e8-e81394e03973
-- title:
--   Pullback Comparison: at Log subst
-- statement:
--   The Pullback Comparison construction uses the at Log subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L599-L640
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L599-L640

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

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

theorem Formalism.L2.KerInert.PullbackComparison.atLog_subst {N N' r : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
    (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])
    (b b' : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (c : (D.what₂.Tau × Fin N' × Fin N) → (D.what₂.Tau × Fin N' × Fin N) → ℂ_[p])
    (hc : ∀ s i, ∑ k, c s k * lamC lam (embT D k.1 (b i k.2.1 k.2.2)) =
      lamC lam (embT D s.1 (b' i s.2.1 s.2.2)))
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    atLog D lam Λ C wq b (MvPowerSeries.subst (fun s => ((∑ k, c s k • MvPolynomial.X k :
      MvPolynomial (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p])) F) =
      atLog D lam Λ C wq b' F := by sorry
