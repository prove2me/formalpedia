-- Prove2me | Theorems.hex_50.hex_63.Thm_Formalism_L2_KerInert_PullbackComparison_pSer_comp
-- name    : Formalism.L2.KerInert.PullbackComparison.pSer_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:46:00.908483+00:00
-- url     : https://prove2.me/theorems/5063212e-86b3-5e40-a9cd-32d5b9060aae
-- title:
--   Pullback Comparison: p Ser comp
-- statement:
--   The Pullback Comparison construction uses the p Ser comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L237-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L237-L307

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.pSer_comp (H : VC D N N' → ℂ) (hH : AnalyticOnNhd ℂ H Set.univ)
    (hq : ∀ β, taylor D H β ∈ Qbar)
    (A : VC D N N' →L[ℂ] VC D N N') (hA : ∀ s k, cz D (A (coordV D k)) s ∈ Qbar)
    {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) :
    pSer D lam (H ∘ A) = MvPowerSeries.subst
      (fun s => ((∑ k, lamC lam (cz D (A (coordV D k)) s) • MvPolynomial.X k :
         MvPolynomial (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
           MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p])) (pSer D lam H) := by sorry
