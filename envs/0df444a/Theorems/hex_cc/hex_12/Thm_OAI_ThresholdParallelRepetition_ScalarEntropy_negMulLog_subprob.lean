-- Prove2me | Theorems.hex_cc.hex_12.Thm_OAI_ThresholdParallelRepetition_ScalarEntropy_negMulLog_subprob
-- name    : OAI.ThresholdParallelRepetition.ScalarEntropy.negMulLog_subprob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T10:58:11.182297+00:00
-- url     : https://prove2.me/theorems/cc129c51-c021-4886-a493-91cfacbe3367
-- title:
--   Jensen's inequality for $-t\log t$ with sub-probability weights
-- statement:
--   Let $\eta:[0,\infty)\to\mathbb{R}$ be the entropy function $\eta(t)=-t\log t$, with $\eta(0)=0$. Let $\iota$ be a finite index set, let $(w_i)_{i\in\iota}$ be weights with $w_i\ge0$ and $\sum_iw_i\le1$, and let $(t_i)_{i\in\iota}$ be points with $t_i\ge0$. Then
--
--   $$
--   \sum_{i\in\iota}w_i\,\eta(t_i)\;\le\;\eta\Bigl(\sum_{i\in\iota}w_i\,t_i\Bigr).
--   $$
--
--   This is Jensen's inequality for the concave function $\eta$, extended from probability weights to sub-probability weights; the extension is possible because $\eta(0)=0$. It is the scalar inequality behind entropy bounds for spectral decompositions and measurement statistics with subnormalized weights.
--
--   **Formalization Note** $\eta$ is `Real.negMulLog`, defined on all of $\mathbb{R}$ as $-t\log t$ with Lean's $\log0=0$, so $\eta(0)=0$; only its values on $[0,\infty)$ enter here. The index type $\iota$ may be empty, in which case both sides are $0$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/EntangledGames/RelativeEntropy.lean#L13-L30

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

open OAI OAI.ThresholdParallelRepetition
universe u_ι u_α u_β u_n u_m
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

theorem OAI.ThresholdParallelRepetition.ScalarEntropy.negMulLog_subprob {ι : Type u_ι} [Fintype ι]
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (ht : ∀ i, 0 ≤ t i) :
    (∑ i, w i * Real.negMulLog (t i)) ≤ Real.negMulLog (∑ i, w i*t i) := by sorry
