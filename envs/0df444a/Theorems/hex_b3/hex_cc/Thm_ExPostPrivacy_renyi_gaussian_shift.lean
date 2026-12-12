-- Prove2me | Theorems.hex_b3.hex_cc.Thm_ExPostPrivacy_renyi_gaussian_shift
-- name    : ExPostPrivacy.renyi_gaussian_shift
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:34:03.815904+00:00
-- url     : https://prove2.me/theorems/b3cce017-9d54-58f0-a1c6-2e0547608aa3
-- title:
--   Exact Rényi divergence of an equal-variance Gaussian pair
-- statement:
--   For two real Gaussian laws with means $x,y$ and common variance $v>0$, the Rényi divergence of order $a>1$ from the first to the second equals $a(x-y)^2/(2v)$.
-- source:
--   Supporting result for Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 2.2. This is an auxiliary statement in the textbook formalization.

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory ZCDPtoGDP.Sharp
open scoped ProbabilityTheory ENNReal NNReal

namespace ExPostPrivacy

theorem renyi_gaussian_shift (a x y v : ℝ) (ha : 1 < a) (hv : 0 < v) :
    renyiDiv a (gaussianReal x v.toNNReal) (gaussianReal y v.toNNReal) =
      ((a * (x-y)^2 / (2*v) : ℝ) : EReal) := by sorry

end ExPostPrivacy
