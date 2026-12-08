-- Prove2me | Theorems.hex_b2.hex_9c.Thm_RedundancyFreeHam_eq_14
-- name    : RedundancyFreeHam.eq_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:41.503086+00:00
-- url     : https://prove2.me/theorems/b29c932e-cb88-5b45-bb97-2b7cc80f4c3c
-- title:
--   Eq. (14): $\Pr_{Y\sim\mu_\beta}[S\subseteq\mathrm{supp}\,Y]\le\prod_{i\in S}(\beta J_i/2)^2$
-- statement:
--   Let $A$ be an anticommutation graph on $m$ generators, $J_i\ge0$ and $\beta\ge0$, and let $\mu_\beta(y)=|a_y|^2/\hat Z$ be the HDQI error distribution of the relaxed Hamiltonian $\hat H=\sum_iJ_i\hat P_i$. Then for every $S\subseteq[m]$
--
--   $$\Pr_{Y\sim\mu_\beta}[S\subseteq\operatorname{supp}Y]\le\prod_{i\in S}\Bigl(\frac{\beta J_i}2\Bigr)^2\qquad(14).$$
--
--   The error weights thus decay quadratically in $\beta$ per generator, as for a binary symmetric channel in the commuting case.
--
--   Differences from the source:
--   - encoding: A the anticommutation matrix of the physical Paulis P_i → an arbitrary simple graph A on m vertices; reason: μ_β depends only on A, J, β, and every graph is the anticommutation graph of its canonical realization
-- source:
--   arXiv:2610.03697v1, Eq. (14) (Section II, proved in Appendix A 2), p. 4 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Eq. (14), p. 4; Appendix A 2, pp. 31-32)

import Mathlib
import Definitions.hex_6d.hex_61.Def_RedundancyFreeHam_HDQI

namespace RedundancyFreeHam

/-- **HDQI error weights** (arXiv:2610.03697v1, Eq. (14), p. 4; proved in Appendix A 2). For an
anticommutation graph `A` on `m` generators, couplings `J_i ≥ 0` and `β ≥ 0`, the HDQI error
distribution `μ_β(y) = |a_y|²/Ẑ` satisfies, for every `S ⊆ [m]`,
`Pr_{Y∼μ_β}[S ⊆ supp Y] ≤ ∏_{i∈S} (βJ_i/2)²`. -/
theorem eq_14 (m : ℕ) (A : SimpleGraph (Fin m)) [DecidableRel A.Adj] (J : Fin m → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (β : ℝ) (hβ : 0 ≤ β) (S : Finset (Fin m)) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin 2 => ∀ i ∈ S, y i = 1), hdqiMu A J β y ≤
      ∏ i ∈ S, (β * J i / 2) ^ 2 := by sorry

end RedundancyFreeHam
