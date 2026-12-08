-- Prove2me | Theorems.hex_9d.hex_05.Thm_QChanStein_corollary_6_1
-- name    : QChanStein.corollary_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:48.441002+00:00
-- url     : https://prove2.me/theorems/9d05a694-f340-597c-b34b-0ddbcdd62950
-- title:
--   Corollary 6.1 — exact strong-converse exponent $E^S_{sc}(r)=\sup_{p>1}\frac{p-1}p(r-\widetilde D^\infty_p)$ for par, ada, gen, positive iff $r>D^\infty$
-- statement:
--   **Corollary 6.1 (Exact exponent and its threshold).** For finite-dimensional CPTP maps $\mathcal N,\mathcal M:A\to B$ with $\operatorname{supp}J^{\mathcal N}\subseteq\operatorname{supp}J^{\mathcal M}$, every $r>0$, and $S\in\{\mathrm{par},\mathrm{ada},\mathrm{gen}\}$,
--   $$E^S_{sc}(r)=\sup_{p>1}\frac{p-1}{p}\Big(r-\widetilde D^\infty_p(\mathcal N\|\mathcal M)\Big)\qquad(6.5).$$
--   The common exponent is strictly positive if and only if $r>D^\infty(\mathcal N\|\mathcal M)$. Here $E^S_{sc}(r)$ is the strong-converse exponent (6.4): the infimum of $\limsup_n-\frac1n\log a_n$ over sequences of testers of class $S$ with $\liminf_n-\frac1n\log b_n\ge r$ ($-\log0=+\infty$).
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: supp J^N ⊆ supp J^M → SuppLE (choi N) (choi M), i.e. ker J^M ⊆ ker J^N; reason: equivalent for positive semidefinite J^N, J^M
--   - encoding: extended values in (−∞, +∞] with −log 0 = +∞ → EReal; β, probabilities in exponents and exp of divergences in [0, ∞] (ENNReal, ENNReal.log 0 = ⊥, EReal.exp); reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: channel divergences: sup over pure ψ_RA with R ≃ A (2.10), regularization lim_k = sup_k (2.11) → published stabDiv (references ℂ^{k+1} of every dimension) and regDiv (supremum over n ≥ 1); reason: the paper states that both give the same value (p. 5)
--   - encoding: tester sequences (T_{1,n}, T_{2,n}) ∈ S for all n → T : ∀ n : ℕ, an n-slot tester of class S, including n = 0 (normalizer 1); reason: the n = 0 term changes neither liminf nor limsup
--   - encoding: S ∈ {par, ada, gen} → an arbitrary S : TesterClass, both clauses; reason: the three classes of Definitions 2.1-2.3
-- source:
--   arXiv:2609.30268v1, Corollary 6.1, p. 17

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Corollary 6.1 (Exact exponent and its threshold), arXiv:2609.30268v1, p. 17. For CPTP
`N, M` with `supp J^N ⊆ supp J^M`, every `r > 0` and `S ∈ {par, ada, gen}`:
`E^S_sc(r) = sup_{p>1} ((p−1)/p)(r − D̃^∞_p(N‖M))` (6.5), and this exponent is strictly positive
if and only if `r > D^∞(N‖M)`. -/
theorem corollary_6_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (hsupp : SuppLE (choi N) (choi M)) (r : ℝ) (hr : 0 < r) (S : TesterClass) :
    Esc S r N M =
      (⨆ (p : ℝ) (_ : 1 < p), (((p - 1) / p : ℝ) : EReal) * ((r : EReal) - regDiv p N M)) ∧
    (0 < Esc S r N M ↔ regRelEnt N M < (r : EReal)) := by sorry

end QChanStein
