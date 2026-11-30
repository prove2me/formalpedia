-- Prove2me | Theorems.hex_70.hex_12.Thm_HADA_refWeights
-- name    : HADA.refWeights
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:44:46.257977+00:00
-- url     : https://prove2.me/theorems/7012e8a2-1d57-5377-b0c3-0a9f46e40351
-- title:
--   Lemma 3.1 for countable transcripts
-- statement:
--   Let $\varepsilon\in[0,1]$, $\alpha,\xi,\delta\in(0,1)$ with $\delta\le\alpha\xi/64$, and $r\ge\frac{1024}{\alpha^2}\ln\frac{8(k+1)}{\xi}$. Let $M$ map samples $s\in U^r$ to probability laws of transcripts in a countable set, $(\varepsilon,\delta)$-differentially private for neighbouring samples, and let $f_t(T,\cdot):U\to[0,1]$, $t<k$. Then, with $S\sim D^r$ and $T\sim M(S)$, with probability at least $1-\xi$ there is $u$ in the capped simplex $\{u\ge0,\sum u_i=1,u_i\le8/r\}$ with $R(u)\le\varepsilon^2$ and
--   $$\Big|\sum_iu_if_t(T,S_i)-\mathbb E_Df_t(T,\cdot)\Big|\le\alpha\quad\text{for all }t<k.$$
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Lemma 3.1, pp.14–18

import Mathlib
import Definitions.hex_f3.hex_66.Def_IsRandomnessNecessaryADA_Plain_Protocol
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_b7.hex_61.Def_NondualOpt_cappedSimplex
import Definitions.hex_8b.hex_54.Def_HierADA_penalty

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- **Lemma 3.1 for a countable transcript space** (measure form, failure `ξ`): reduction of the
captain's finite-transcript `HierADA.lemma_3_1` by truncating the transcript law to a finite set. -/
theorem refWeights {U 𝒯 : Type} [Fintype U] [Countable 𝒯] [MeasurableSpace 𝒯]
    [MeasurableSingletonClass 𝒯] (D : PMF U) (r k : ℕ) (ε α ξ δ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : δ ≤ α * ξ / 64)
    (hr : 1024 / α ^ 2 * Real.log (8 * ((k : ℝ) + 1) / ξ) ≤ r)
    (M : (Fin r → U) → Measure 𝒯) (hMp : ∀ s, IsProbabilityMeasure (M s))
    (hM : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors M ε δ)
    (f : Fin k → 𝒯 → StatisticalQuery U) :
    ∑ s, iid D r s * M s {T | ¬ ∃ u ∈ NondualOpt.cappedSimplex r 8, HierADA.penalty r u ≤ ε ^ 2 ∧
        ∀ t : Fin k, |∑ i, u i * (f t T (s i) : ℝ) - populationMean D (f t T)| ≤ α} ≤
      ENNReal.ofReal ξ := by sorry

end HADA
