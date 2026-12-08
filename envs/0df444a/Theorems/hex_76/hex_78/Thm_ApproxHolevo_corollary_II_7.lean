-- Prove2me | Theorems.hex_76.hex_78.Thm_ApproxHolevo_corollary_II_7
-- name    : ApproxHolevo.corollary_II_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:01.11524+00:00
-- url     : https://prove2.me/theorems/7678b79a-3418-5ee8-aba0-792ca7c5a535
-- title:
--   Corollary II.7: $C(\mathcal N)\le\chi(\mathcal M)+2\varepsilon\log|B|+g(\varepsilon)$ for a weakly additive $\mathcal M$ within $\varepsilon$, and the $3\varepsilon$ bound
-- statement:
--   Let $\mathcal N:A\to B$ be a quantum channel and $\mathcal M:A\to B$ a quantum channel with weakly additive Holevo information, $\chi(\mathcal M^{\otimes n})=n\chi(\mathcal M)$ for all $n\in\mathbb N$. If $\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$ for some $\varepsilon\in[0,1]$, then
--   $$C(\mathcal N)\le\chi(\mathcal M)+2\varepsilon\log|B|+g(\varepsilon)\le\chi(\mathcal N)+3\varepsilon\log|B|+2g(\varepsilon),$$
--   logarithms base 2, $g$ as in (8).
--
--   Differences from the source:
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: C(N) = lim_{n→∞} χ(N^{⊗n})/n (Eq. (7)) → capC N = sup_{n ≥ 1} χ(N^{⊗n})/n; reason: χ is superadditive, so by Fekete the limit exists and equals the supremum
--   - encoding: χ(N) = max over ensembles (Eq. (4)) → real sSup over finite ensembles of mixed states; reason: for a channel the set is nonempty, bounded by log|B| and the maximum is attained, so sup = max
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
--   - encoding: χ(M^{⊗n}) = nχ(M) for all n ∈ ℕ → for all n : ℕ, including n = 0; reason: at n = 0 both sides are 0 (one-dimensional output), so the hypothesis is the same
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Corollary II.7, p. 6

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Corollary II.7**, arXiv:1709.01111v3, p. 6. Let `N : A → B` be a channel and `M : A → B` a
channel with weakly additive Holevo information, `χ(M^{⊗n}) = nχ(M)` for all `n`. If
`½‖N − M‖⋄ ≤ ε` for some `ε ∈ [0, 1]`, then
`C(N) ≤ χ(M) + 2ε log|B| + g(ε) ≤ χ(N) + 3ε log|B| + 2g(ε)`. -/
theorem corollary_II_7 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N M : Matrix A A ℂ → Matrix B B ℂ) (hN : IsChannel N) (hM : IsChannel M)
    (hadd : ∀ n : ℕ, chi (chanPow n M) = n * chi M)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hclose : (1 / 2 : ℝ) * dnorm (N - M) ≤ ε) :
    capC N ≤ chi M + 2 * ε * Real.logb 2 (Fintype.card B) + g ε ∧
      chi M + 2 * ε * Real.logb 2 (Fintype.card B) + g ε ≤
        chi N + 3 * ε * Real.logb 2 (Fintype.card B) + 2 * g ε := by sorry

end ApproxHolevo
