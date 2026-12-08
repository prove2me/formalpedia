-- Prove2me | Theorems.hex_52.hex_47.Thm_ApproxHolevo_corollary_III_7
-- name    : ApproxHolevo.corollary_III_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:00.406688+00:00
-- url     : https://prove2.me/theorems/524702f3-0a1f-5582-ab14-3513e6e09117
-- title:
--   Corollary III.7: $C(\mathcal N)\le\chi(\mathcal M)+2\varepsilon\log|B|+g(\varepsilon)\le\chi(\mathcal N)+3\varepsilon\log|B|+2g(\varepsilon)$ with $\varepsilon=\mathrm{EB}(\mathcal N)$
-- statement:
--   Let $\mathcal N:A\to B$ be a quantum channel and $\varepsilon:=\mathrm{EB}(\mathcal N)$. Then
--   $$C(\mathcal N)\le\chi(\mathcal M)+2\varepsilon\log|B|+g(\varepsilon)\le\chi(\mathcal N)+3\varepsilon\log|B|+2g(\varepsilon),$$
--   where $\mathcal M:A\to B$ is the entanglement-breaking channel achieving the minimum in Definition III.6. The Lean statement has two parts: (i) an entanglement-breaking channel $\mathcal M$ with $\frac12\|\mathcal N-\mathcal M\|_\diamond=\mathrm{EB}(\mathcal N)$ exists; (ii) the chain holds for every entanglement-breaking channel $\mathcal M$ and every $\varepsilon\in[0,1]$ with $\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$.
--
--   Differences from the source:
--   - reading: "M the entanglement-breaking channel achieving the minimum in Definition III.6" → conjunct (i) asserts that the minimum is attained; reason: the corollary presupposes the minimizer
--   - generalization: the chain for the minimizer M with ε = EB(N) → the chain for every entanglement-breaking M and every ε ∈ [0,1] with ½‖N − M‖⋄ ≤ ε; reason: with the M of (i) and ε = EB(N) this is the printed chain
--   - encoding: EB(N), the smallest ε ∈ [0,1] with min_{M ∈ E} ½‖N − M‖⋄ ≤ ε; entanglement-breaking = separable Choi operator → sInf {ε ∈ [0,1] | ∃ M within ε}; separable = finite sum of tensor products of PSD operators; reason: the set contains 1 for a channel, so the infimum is the smallest such ε
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: C(N) = lim_{n→∞} χ(N^{⊗n})/n (Eq. (7)) → capC N = sup_{n ≥ 1} χ(N^{⊗n})/n; reason: χ is superadditive, so by Fekete the limit exists and equals the supremum
--   - encoding: χ(N) = max over ensembles (Eq. (4)) → real sSup over finite ensembles of mixed states; reason: for a channel the set is nonempty, bounded by log|B| and the maximum is attained, so sup = max
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Corollary III.7, p. 8

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
import Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Corollary III.7**, arXiv:1709.01111v3, p. 8. Let `N : A → B` be a channel and `ε := EB(N)`.
Then `C(N) ≤ χ(M) + 2ε log|B| + g(ε) ≤ χ(N) + 3ε log|B| + 2g(ε)`, where `M : A → B` is the
entanglement-breaking channel achieving the minimum in Definition III.6.
Stated as: (i) the minimum is attained by an entanglement-breaking channel `M`; (ii) the chain
holds for every entanglement-breaking `M` and every `ε ∈ [0, 1]` with `½‖N − M‖⋄ ≤ ε` (with the
`M` of (i) and `ε = EB(N)` this is the printed chain). -/
theorem corollary_III_7 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) (hN : IsChannel N) :
    (∃ M : Matrix A A ℂ → Matrix B B ℂ, IsChannel M ∧ IsEntanglementBreaking M ∧
      (1 / 2 : ℝ) * dnorm (N - M) = ebParam N) ∧
    (∀ M : Matrix A A ℂ → Matrix B B ℂ, IsChannel M → IsEntanglementBreaking M →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (1 / 2 : ℝ) * dnorm (N - M) ≤ ε →
        capC N ≤ chi M + 2 * ε * Real.logb 2 (Fintype.card B) + g ε ∧
        chi M + 2 * ε * Real.logb 2 (Fintype.card B) + g ε ≤
          chi N + 3 * ε * Real.logb 2 (Fintype.card B) + 2 * g ε) := by sorry

end ApproxHolevo
