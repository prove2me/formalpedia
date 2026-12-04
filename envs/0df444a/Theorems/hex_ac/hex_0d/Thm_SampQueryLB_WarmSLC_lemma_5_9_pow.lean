-- Prove2me | Theorems.hex_ac.hex_0d.Thm_SampQueryLB_WarmSLC_lemma_5_9_pow
-- name    : SampQueryLB.WarmSLC.lemma_5_9_pow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T06:09:48.628597+00:00
-- url     : https://prove2.me/theorems/ac0d4baa-feaf-559e-ab16-df9a2a4a3cdc
-- title:
--   Lemma 5.9 — parameter bounds: $K\ge2(Q+1)^2$, $2(Q+1)e^{-Kr^2/(4(Q+1)^2)}\le\zeta<\frac12$, $Qr<P^{-1/2}$, $M\le n^2$, $e_h\le n^{-10}$ (with the recursion $e_i=\zeta+2^Q(e_{i-1}+\delta)$)
-- statement:
--   With the parameters of §5.4.1, $\zeta=e^{-Q^2}n^{-300}$, $r=\big(1204(Q+1)^2(Q^2+\log n)/K\big)^{1/2}$, $M=|\mathcal P|[Q(h+1)(d_n+1)+1]$, $\delta=\frac32\zeta M$, $e_0=\zeta$, $e_i=\zeta+2^{Q}(e_{i-1}+\delta)$:
--
--   **Lemma 5.9.** For all sufficiently large $n$:
--   (i) $K\ge2(Q+1)^2$ and $2(Q+1)e^{-Kr^2/(4(Q+1)^2)}\le\zeta<\frac12$;
--   (ii) $Qr<P^{-1/2}$;
--   (iii) $M\le n^2$ and $e_h\le n^{-10}$.
--
--   These are the numerical facts that close the level induction of §5.4.
--
--   **Formalization Note.** The first formal statement of this lemma, `SampQueryLB.WarmSLC.lemma_5_9`, used the recursion $e_i=\zeta+2Q(e_{i-1}+\delta)$ (definition `eP`), with the exponent read as a product. This statement uses the printed recursion (definition `ePow`). It implies the first one, because $2Q\le2^Q$ for $Q\ge2$ and all terms are nonnegative. The discrepancy was pointed out by shosonoda.
--
--   Differences from the source: none.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 45, Lemma 5.9 (PDF p. 48)

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_67.hex_c9.Def_SampQueryLB_WarmSLC_ErrorRecursion

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
namespace SampQueryLB.WarmSLC

/-- Lemma 5.9 (parameter bounds), with the error recursion `e_i = ζ + 2^Q (e_{i−1} + δ)` of
§5.4.1 as printed (`ePow`). -/
theorem lemma_5_9_pow :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      (2 * (QQ n + 1) ^ 2 ≤ KK n ∧
        2 * ((QQ n : ℝ) + 1) * Real.exp (-((KK n : ℝ) * rP n ^ 2 / (4 * ((QQ n : ℝ) + 1) ^ 2))) ≤
          zetaP n ∧ zetaP n < 1 / 2) ∧
      (QQ n : ℝ) * rP n < (PP n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (MP n ≤ n ^ 2 ∧ ePow n (hh n) ≤ ((n : ℝ) ^ 10)⁻¹) := by sorry

end SampQueryLB.WarmSLC
