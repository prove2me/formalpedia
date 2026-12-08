-- Prove2me | Theorems.hex_5d.hex_1d.Thm_QChanStein_weighted_score_bound
-- name    : QChanStein.weighted_score_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:53.310181+00:00
-- url     : https://prove2.me/theorems/5d1d9dca-bbae-5ba0-a040-e8aa69e11842
-- title:
--   Weighted-score bound (4.9): every general tester obeys $a\le\lambda b+g_n\Delta_n(\lambda)$ (Section 4, p. 10)
-- statement:
--   Let $\mathcal N,\mathcal M:A\to B$ be CPTP, $n\ge1$ and $\lambda>0$. Every general $n$-slot tester $(T_1,T_2)$ (2.6) with acceptance pair $(a,b)$ obeys
--   $$a\le\lambda b+g_n\Delta_n(\lambda)\qquad(4.9).$$
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: acceptance pair a = Tr[T1 (J^N)^{⊗n}], b = Tr[T1 (J^M)^{⊗n}] (2.8) → accProb N n T.1, accProb M n T.1 (real part of the trace); reason: the trace of a product of positive semidefinite matrices is real
--   - encoding: n-slot testers with n a positive integer → hypothesis 1 ≤ n; reason: the paper's slot number n is a positive integer
-- source:
--   arXiv:2609.30268v1, Weighted-score bound (4.9) (Section 4, p. 10), p. 10

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Weighted-score bound (4.9) (arXiv:2609.30268v1, Section 4, p. 10): every general `n`-slot
tester with acceptance pair `(a, b)` obeys `a ≤ λb + g_n Δ_n(λ)` for every `λ > 0`. -/
theorem weighted_score_bound {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (hl : 0 < l) :
    ∀ T ∈ genTesters a b n,
      accProb N n T.1 ≤ l * accProb M n T.1 + (gFactor a b n : ℝ) * Delta n l N M := by sorry

end QChanStein
