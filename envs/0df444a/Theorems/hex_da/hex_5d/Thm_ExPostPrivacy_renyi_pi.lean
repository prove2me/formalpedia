-- Prove2me | Theorems.hex_da.hex_5d.Thm_ExPostPrivacy_renyi_pi
-- name    : ExPostPrivacy.renyi_pi
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:34:04.265602+00:00
-- url     : https://prove2.me/theorems/da5d4338-1dfb-5325-9db7-a3d441a024e4
-- title:
--   Rényi tensorization for finite independent products
-- statement:
--   Fix any order $a>1$. If the divergence from $P_i$ to $Q_i$ is at most $c_i$ for every coordinate of a finite family of probability laws, then the divergence from their independent product to the corresponding product of the $Q_i$ is at most the sum of these real bounds.
-- source:
--   Supporting result for Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 2.2. This is an auxiliary statement in the textbook formalization.

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory ZCDPtoGDP.Sharp
open scoped ProbabilityTheory ENNReal NNReal

namespace ExPostPrivacy

theorem renyi_pi {d : ℕ} {Y : Type} [MeasurableSpace Y] (a : ℝ) (ha : 1 < a)
    (P Q : Fin d → Measure Y) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (c : Fin d → ℝ) (h : ∀ i, renyiDiv a (P i) (Q i) ≤ (c i : EReal)) :
    renyiDiv a (Measure.pi P) (Measure.pi Q) ≤ ((∑ i, c i : ℝ) : EReal) := by sorry

end ExPostPrivacy
