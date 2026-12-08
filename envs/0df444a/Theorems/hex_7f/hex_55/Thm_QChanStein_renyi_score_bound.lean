-- Prove2me | Theorems.hex_7f.hex_55.Thm_QChanStein_renyi_score_bound
-- name    : QChanStein.renyi_score_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:56.691049+00:00
-- url     : https://prove2.me/theorems/7f551e66-5dc8-5b89-b3ee-ff44628160da
-- title:
--   Rényi score bound (4.12)-(4.13): $a^pb^{1-p}\le e^{(p-1)\widetilde D_p(n)}$ for parallel tests and $\Delta_n(\lambda)\le\lambda^{1-p}e^{(p-1)\widetilde D_p(n)}$ (Section 4.1, p. 11)
-- statement:
--   Let $\mathcal N,\mathcal M:A\to B$ be CPTP with $\operatorname{supp}J^{\mathcal N}\subseteq\operatorname{supp}J^{\mathcal M}$ (the standing assumption from p. 11), $n\ge1$ and $p>1$, and put $K=\exp[(p-1)\widetilde D_p(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})]$ (channel sandwiched Rényi divergence (4.10), (2.10)). Every parallel test with acceptance pair $(a,b)$ obeys $a^pb^{1-p}\le K$ (4.12), with the case $a=b=0$ contributing zero; and for every $\lambda>0$,
--   $$\Delta_n(\lambda)\le\lambda^{1-p}\exp\big[(p-1)\widetilde D_p(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})\big]\qquad(4.13).$$
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: supp J^N ⊆ supp J^M → SuppLE (choi N) (choi M), i.e. ker J^M ⊆ ker J^N; reason: equivalent for positive semidefinite J^N, J^M
--   - encoding: extended values in (−∞, +∞] with −log 0 = +∞ → EReal; β, probabilities in exponents and exp of divergences in [0, ∞] (ENNReal, ENNReal.log 0 = ⊥, EReal.exp); reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: channel divergences: sup over pure ψ_RA with R ≃ A (2.10), regularization lim_k = sup_k (2.11) → published stabDiv (references ℂ^{k+1} of every dimension) and regDiv (supremum over n ≥ 1); reason: the paper states that both give the same value (p. 5)
--   - encoding: acceptance pair a = Tr[T1 (J^N)^{⊗n}], b = Tr[T1 (J^M)^{⊗n}] (2.8) → accProb N n T.1, accProb M n T.1 (real part of the trace); reason: the trace of a product of positive semidefinite matrices is real
--   - encoding: a^p b^{1−p} ≤ K, the case a = b = 0 contributing zero (4.12) → a^p ≤ K · b^{p−1} in [0, ∞]; reason: equivalent for b > 0; for b = 0 it says a = 0, which the page states ('a > 0 then implies b > 0')
--   - encoding: n-slot testers with n a positive integer → hypothesis 1 ≤ n; reason: the paper's slot number n is a positive integer
-- source:
--   arXiv:2609.30268v1, Rényi score bound (4.13) (Section 4.1, p. 11), p. 11

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Rényi score bound (4.12)-(4.13) (arXiv:2609.30268v1, Section 4.1, p. 11). Under Choi support
inclusion, for `p > 1` and `n ≥ 1`, with `K = exp[(p−1) D̃_p(N^{⊗n}‖M^{⊗n})]`: every parallel
test obeys `a^p b^{1−p} ≤ K` (4.12) (multiplied out: `a^p ≤ K b^{p−1}`, which at `b = 0` says
`a = 0`), and `Δ_n(λ) ≤ λ^{1−p} K` for every `λ > 0` (4.13). -/
theorem renyi_score_bound {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (hsupp : SuppLE (choi N) (choi M)) (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p) :
    (∀ T ∈ parTesters a b n,
      ENNReal.ofReal (accProb N n T.1 ^ p) ≤
        EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) *
          ENNReal.ofReal (accProb M n T.1 ^ (p - 1))) ∧
    ∀ l : ℝ, 0 < l →
      ENNReal.ofReal (Delta n l N M) ≤
        ENNReal.ofReal (l ^ (1 - p)) *
          EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) := by sorry

end QChanStein
