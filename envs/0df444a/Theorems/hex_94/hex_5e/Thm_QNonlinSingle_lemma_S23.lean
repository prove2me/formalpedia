-- Prove2me | Theorems.hex_94.hex_5e.Thm_QNonlinSingle_lemma_S23
-- name    : QNonlinSingle.lemma_S23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:27.414558+00:00
-- url     : https://prove2.me/theorems/945e3d2a-0149-52c0-a8c6-59efc3b06f39
-- title:
--   Lemma S23 — TV(P^ℬ_{0,N}, P^ℬ_{1,N}) ≤ N(N−1)⋯(N−t+1)/((d+1)⋯(d+t−1)) ≤ N^t/d^{t−1}
-- statement:
--   For integers $d\ge t\ge2$, $N\ge0$ and every fixed orthonormal basis $\mathcal B$ of $\mathbb C^d$, the outcome laws of the two weighted ensembles satisfy $\mathrm{TV}(P^{\mathcal B}_{0,N},P^{\mathcal B}_{1,N})\le\frac{N(N-1)\cdots(N-t+1)}{(d+1)\cdots(d+t-1)}\le\frac{N^t}{d^{t-1}}$.
--
--   Differences from the source:
--
--   - encoding: an orthonormal basis ℬ = {|u_i⟩} of ℂ^d → the columns of a unitary V : U d; reason: every orthonormal basis is the column set of a unitary
-- source:
--   arXiv:2605.09958v2, Lemma S23, SM p. 44 (PDF 54)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_d0.hex_ea.Def_QNonlinSingle_LowerBound
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S23, SM p. 44 (PDF 54): for integers `d ≥ t ≥ 2`, `N ≥ 0` and any
fixed orthonormal basis `ℬ` of `ℂ^d` (the columns of a unitary `V`), the outcome laws of the two
weighted ensembles satisfy
`TV(P^ℬ_{0,N}, P^ℬ_{1,N}) ≤ N(N−1)⋯(N−t+1)/((d+1)⋯(d+t−1)) ≤ N^t/d^{t−1}`. -/
theorem lemma_S23 (d t N : ℕ) (V : U d) (htd : t ≤ d) (ht : 2 ≤ t) :
    tvDist (hardOutcomeProb t V 0 N) (hardOutcomeProb t V 1 N) ≤
        (N.descFactorial t : ℝ) / ∏ i ∈ Finset.Ico 1 t, ((d : ℝ) + i) ∧
      (N.descFactorial t : ℝ) / ∏ i ∈ Finset.Ico 1 t, ((d : ℝ) + i) ≤
        (N : ℝ) ^ t / (d : ℝ) ^ (t - 1) := by sorry

end QNonlinSingle
