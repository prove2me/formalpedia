-- Prove2me | Theorems.hex_99.hex_79.Thm_CalibMechDesign_finiteDynamicRevelation
-- name    : CalibMechDesign.finiteDynamicRevelation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:47:11.233582+00:00
-- url     : https://prove2.me/theorems/9979aa82-a2f6-5da3-a662-67b940ce64c7
-- title:
--   Dynamic revelation with finite message and allocation sets
-- statement:
--   Consider a finite-state dynamic mechanism with a finite nonempty message alphabet, i.i.d. types and an optimal behavioral response. There is a direct mechanism in which full participation and truthful reporting are optimal and which gives the outside allocation permanently after any refusal. At every horizon $T$ the mechanisms induce identical laws:
--   $$\mathcal L_{\phi,\sigma}(\omega,\theta^T,a^T)=\mathcal L_{\tilde\phi,\mathrm{truth}}(\omega,\theta^T,a^T).$$
--
--   This finite-message instance of the revelation principle applies to the mechanisms in Theorem 4.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix D.3.1, Theorem D.1 and (D.9), pp. 69–71. Finite-message special case with an arbitrary probability prior.

import Theorems.hex_a4.hex_f5.Thm_CalibMechDesign_finiteChannelMarginal
import Definitions.hex_f1.hex_3b.Def_CalibMechDesign_FinitePlayTable
open CalibMechDesign CalibMechDesign.PlayTable MeasureTheory ProbabilityTheory Finset Filter Topology Classical
open scoped ENNReal

theorem CalibMechDesign.finiteDynamicRevelation {Ω Θ M A : Type*} [Fintype Ω] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (m0 : M) (φ : DynMech Ω M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hbr : IsBestResponse ρ f a0 u φ st) :
    ∃ ψ : DynMech Ω Θ A, ψ.IsMarkov ∧ IsFullParticipation a0 ψ ∧ IsBestResponse ρ f a0 u ψ truthful ∧
      ∀ T, (playLaw ρ f a0 φ st T).map outcomePath = (playLaw ρ f a0 ψ truthful T).map outcomePath := by sorry
