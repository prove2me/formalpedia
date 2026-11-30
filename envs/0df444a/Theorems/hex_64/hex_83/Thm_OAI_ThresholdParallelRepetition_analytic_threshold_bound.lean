-- Prove2me | Theorems.hex_64.hex_83.Thm_OAI_ThresholdParallelRepetition_analytic_threshold_bound
-- name    : OAI.ThresholdParallelRepetition.analytic_threshold_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:29:16.274699+00:00
-- url     : https://prove2.me/theorems/64832475-0a1c-4f9d-af22-e2b66d3093e3
-- title:
--   Exponential tail bound from a power-weighted threshold inequality
-- statement:
--   Let $v,\delta,\theta,R,E,q$ be real numbers and let $T=\lfloor\theta\rfloor$ be the integer part of $\theta$. Assume
--
--   - $v\ge0$, $0<\delta\le1$ and $v+\delta\le1$;
--   - $\theta\ge2$ and $\delta\theta\ge8$;
--   - $\theta/\delta\le R/4$ and $2/\delta\le R/4$;
--   - $E\le\delta\theta/8$;
--
--   and assume that $q$ satisfies
--
--   $$
--   q\,(v+\delta)^T\le\Bigl(v+\frac\delta2\Bigr)^T+\frac2\delta\,e^{-R}.
--   $$
--
--   Then
--
--   $$
--   q\le e^{-E}.
--   $$
--
--   In the threshold parallel-repetition argument, $v$ is the entangled value of the game, $q$ is the probability that the fraction of won coordinates reaches $v+\delta$, and the hypothesis on $q$ is the form obtained by combining Markov's inequality for the $T$-th moment of the winning rate with an upper bound on that moment. The lemma isolates the purely analytic step that turns this moment estimate into an exponential tail bound.
--
--   **Formalization Note** $T$ is the natural-number floor `⌊θ⌋₊`; no sign condition is imposed on $q$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/EntangledGames/ExponentialBounds.lean#L44-L99

import Mathlib
import Definitions.hex_37.hex_a8.Def_EntangledGames
import Definitions.hex_18.hex_f6.Def_OAI_Probability_EntangledGames_Basic
import Definitions.hex_f2.hex_91.Def_OAI_Probability_EntangledGames_Resolvent
import Definitions.hex_bc.hex_d7.Def_OAI_Probability_EntangledGames_SpectralEntropy
import Definitions.hex_b2.hex_14.Def_OAI_Probability_EntangledGames_Purification
import Definitions.hex_31.hex_ad.Def_OAI_Probability_EntangledGames_MeasurementTransport
import Definitions.hex_7e.hex_8d.Def_OAI_Probability_EntangledGames_HilbertSchmidt
import Definitions.hex_d3.hex_de.Def_OAI_Probability_EntangledGames_SpectralBins
import Definitions.hex_41.hex_0b.Def_OAI_Probability_EntangledGames_CoherentFilters
import Definitions.hex_74.hex_ac.Def_OAI_Probability_EntangledGames_SamplingStrategy
import Definitions.hex_9e.hex_35.Def_OAI_Probability_EntangledGames_CorrelatedSampling
import Definitions.hex_47.hex_b9.Def_OAI_Probability_EntangledGames_FiniteProbability
import Definitions.hex_da.hex_9c.Def_OAI_Probability_EntangledGames_RelativeEntropy
import Definitions.hex_79.hex_66.Def_OAI_Probability_EntangledGames_Resampling
import Definitions.hex_03.hex_2e.Def_OAI_Probability_EntangledGames_EffectExposure
import Definitions.hex_dc.hex_f5.Def_OAI_Probability_EntangledGames_ExposureChain
import Definitions.hex_7f.hex_15.Def_OAI_Probability_EntangledGames_BlockStates
import Definitions.hex_a2.hex_b5.Def_OAI_Probability_EntangledGames_FreshStates
import Definitions.hex_76.hex_17.Def_OAI_Probability_EntangledGames_ExposureData
import Definitions.hex_51.hex_53.Def_OAI_Probability_EntangledGames_Refinement
import Definitions.hex_5d.hex_94.Def_OAI_Probability_EntangledGames_ExposureErrors
import Definitions.hex_49.hex_33.Def_OAI_Probability_EntangledGames_Rounding
import Definitions.hex_d0.hex_31.Def_OAI_Probability_EntangledGames_RepeatedModel
import Definitions.hex_05.hex_59.Def_OAI_Probability_EntangledGames_TestMoments
import Definitions.hex_c6.hex_54.Def_OAI_Probability_EntangledGames_TestExtraction

open OAI OAI.ThresholdParallelRepetition

theorem OAI.ThresholdParallelRepetition.analytic_threshold_bound {v δ θ R E q : ℝ}
    (hv : 0 ≤ v) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : v+δ ≤ 1)
    (hθ : 2 ≤ θ) (hδθ : 8 ≤ δ*θ)
    (hθR : θ/δ ≤ R/4) (hR : 2/δ ≤ R/4) (hE : E ≤ δ*θ/8)
    (hq : q*(v+δ)^(⌊θ⌋₊) ≤ (v+δ/2)^(⌊θ⌋₊)+Real.exp (-R)*(2/δ)) :
    q ≤ Real.exp (-E) := by sorry
