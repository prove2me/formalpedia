-- Prove2me | Theorems.hex_ae.hex_9e.Thm_RankBasedSDI_LoadBalancing_coupling_of_subseq
-- name    : RankBasedSDI.LoadBalancing.coupling_of_subseq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:16.02486+00:00
-- url     : https://prove2.me/theorems/ae9ebb76-ac5f-5df8-aa35-3d561a5a0300
-- title:
--   Subsequence principle for coupling convergence
-- statement:
--   **Subsequence principle for coupling convergence to a continuous limit.**
--
--   Let $Z^n$, $n\in\mathbb N$, be $\mathbb R^m$-valued processes on a probability space $(\Omega,\mathcal F,P)$, with measurable marginals $Z^n(t)$, $t\ge0$, and almost surely càdlàg paths. Let $Z$ be an $\mathbb R^m$-valued process on a probability space $(\Omega',\mathcal F',P')$ whose paths are almost surely continuous on $[0,\infty)$. Suppose that for every strictly increasing $\varphi:\mathbb N\to\mathbb N$ there are a further strictly increasing $\psi$ and a process $W$ (on some probability space) with
--
--   $$
--   \operatorname{Law}(W)=\operatorname{Law}(Z)\qquad\text{and}\qquad Z^{\varphi(\psi(k))}\Rightarrow W \ \ (k\to\infty)
--   $$
--
--   in the coupling sense (Skorokhod representations converging almost surely, uniformly on compact time intervals). Then the whole sequence converges: $Z^n\Rightarrow Z$ in the coupling sense.
--
--   The proof combines the subsequence criterion for weak convergence in a metric space (Billingsley, *Convergence of Probability Measures*, 2nd ed., Theorem 2.6) on $D(\mathbb R_+,\mathbb R^m)$ with the Skorokhod representation theorem (Billingsley, Theorem 6.7). It is the final step of the proof of Proposition 4.1(iii) in Atar–Ichiba: once every subsequential limit is identified as the unique-in-law solution of (SDIR), the entire sequence converges.
--
--   **Formalization Note** The coupling convergence is the mission's `CouplingConverges`; laws are compared via `IdentDistrib` of the path maps indexed by `ℝ≥0`.
-- source:
--   Billingsley, Convergence of Probability Measures, 2nd ed., Thm 2.6 (subsequence criterion) and Thm 6.7 (Skorokhod representation); used in Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(iii) (last paragraph)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem coupling_of_subseq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {m : ℕ} (Z : ℕ → Ω → ℝ → Fin m → ℝ) (Zlim : Ω' → ℝ → Fin m → ℝ)
    (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (hlim : ∀ᵐ ω ∂P', ∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (W : Ω'' → ℝ → Fin m → ℝ),
        IsProbabilityMeasure P'' ∧
        IdentDistrib (fun ω (t : ℝ≥0) => W ω t) (fun ω (t : ℝ≥0) => Zlim ω t) P'' P' ∧
        CouplingConverges P P'' (fun k => Z (φ (ψ k))) W) :
    CouplingConverges P P' Z Zlim := by sorry

end RankBasedSDI.LoadBalancing
