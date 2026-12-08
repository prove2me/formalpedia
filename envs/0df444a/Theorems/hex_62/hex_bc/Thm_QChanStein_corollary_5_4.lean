-- Prove2me | Theorems.hex_62.hex_bc.Thm_QChanStein_corollary_5_4
-- name    : QChanStein.corollary_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:29.420694+00:00
-- url     : https://prove2.me/theorems/62bc5085-5aac-5ed2-ad1c-ac9dd207bbd3
-- title:
--   Corollary 5.4 — modified smooth max-relative entropy AEP: $\frac1n\widetilde D^\delta_{\max,\bullet}\to D^\infty(\mathcal N\|\mathcal M)$ for all four smoothing sets
-- statement:
--   **Corollary 5.4 (Modified smooth max-relative entropy AEP).** For every finite-dimensional CPTP pair $\mathcal N,\mathcal M:A\to B$, every fixed $\delta\in(0,1)$ and $\bullet\in\{\mathrm{all},\mathrm{aff},\mathrm{prod},\mathrm{iid}\}$,
--   $$\lim_{n\to\infty}\frac1n\widetilde D^\delta_{\max,\bullet}(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})=D^\infty(\mathcal N\|\mathcal M)\qquad(5.18).$$
--   The equality includes the extended value $+\infty$ (no support assumption).
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: extended values in (−∞, +∞] with −log 0 = +∞ → EReal; β, probabilities in exponents and exp of divergences in [0, ∞] (ENNReal, ENNReal.log 0 = ⊥, EReal.exp); reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: channel divergences: sup over pure ψ_RA with R ≃ A (2.10), regularization lim_k = sup_k (2.11) → published stabDiv (references ℂ^{k+1} of every dimension) and regDiv (supremum over n ≥ 1); reason: the paper states that both give the same value (p. 5)
--   - encoding: sequences in n ≥ 1 with factor 1/n → sequences on ℕ with (n : ℝ)⁻¹; reason: the n = 0 term does not affect limits
--   - encoding: • ∈ {all, aff, prod, iid} → an arbitrary s : SmoothSet; reason: the four sets of (3.1)
-- source:
--   arXiv:2609.30268v1, Corollary 5.4, p. 15

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Corollary 5.4 (Modified smooth max-relative entropy AEP), arXiv:2609.30268v1, p. 15. For
every CPTP pair `N, M`, every fixed `δ ∈ (0,1)` and `• ∈ {all, aff, prod, iid}`,
`(1/n) D̃^δ_{max,•}(N^{⊗n}‖M^{⊗n}) → D^∞(N‖M)` (5.18), the extended value `+∞` included. -/
theorem corollary_5_4 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (s : SmoothSet) :
    Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * modSmoothDmax s δ n N M) atTop
      (𝓝 (regRelEnt N M)) := by sorry

end QChanStein
