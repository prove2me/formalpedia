-- Prove2me | Theorems.hex_a3.hex_46.Thm_Chemotaxis_Paper1_weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
-- name    : Chemotaxis.Paper1.weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:19.615762+00:00
-- url     : https://prove2.me/theorems/a3460db0-ce1f-55e5-a019-537030b2fee7
-- title:
--   Conditional local product integrability of a weighted heat history
-- statement:
--   Let $\eta,c\in\mathbb R$ be the exponential weight parameter and the moving-frame speed. For elapsed time $\tau>0$, let $P_\tau$ be the conjugated moving heat operator on $\mathbb R$. For a spatial input $g$, its Gaussian representation at position $x$ is
--   $$
--   (P_\tau g)(x)=e^{(\eta^2-c\eta)\tau}\int_{\mathbb R}\frac{\exp\bigl(-(x-y+(c-2\eta)\tau)^2/(4\tau)\bigr)}{\sqrt{4\pi\tau}}g(y)\,dy,
--   $$
--   where $y$ is the spatial integration variable. Let $a\le r$ be real times, with $a$ the initial time and $r$ the observation time, and let $f(q,x)$ be a real-valued history with real time $q$ and real position $x$. Assume that for each $q\in[a,r]$ the spatial slice $f(q,\cdot)$ is almost everywhere strongly measurable, its square is Lebesgue integrable, and $\int_{\mathbb R}f(q,x)^2\,dx\le C$ for a common constant $C\ge0$. Assume that the evolved history $(q,x)\mapsto(P_{r-q}f(q,\cdot))(x)$ is jointly almost everywhere strongly measurable for the product of Lebesgue time measure restricted to $(a,r]$ and Lebesgue space measure. The value at $q=r$ can be ignored because that time slice has product measure zero. Then for any Lebesgue measurable set $A\subseteq\mathbb R$ of finite measure, with indicator $\mathbf 1_A$, one has the conditional integrability conclusion
--   $$
--   (q,x)\longmapsto\mathbf 1_A(x)(P_{r-q}f(q,\cdot))(x)\ \in\ L^1\bigl((a,r]\times\mathbb R,\,dq\,dx\bigr).
--   $$
--
--   This conditional result gives joint absolute integrability in time and space after spatial restriction to a finite-measure set. It does not assert absolute integrability of the unrestricted history over the whole line.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGeneratorRestartNatural.lean, lines 122-250, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_Theorem12WeightedFiniteness
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hjoint : AEStronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - z.1) (f z.1) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume))
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAfin : (volume : Measure ℝ) A < ⊤) :
    Integrable
      (fun z : ℝ × ℝ => A.indicator
        (weightedMovingHeatEta eta c (r - z.1) (f z.1)) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume) := by sorry
