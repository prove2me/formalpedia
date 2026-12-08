-- Prove2me | Theorems.hex_58.hex_53.Thm_AdessoDattaDiscord_separable_two_entropy
-- name    : AdessoDattaDiscord.separable_two_entropy
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:15.410567+00:00
-- url     : https://prove2.me/theorems/58539e5f-9076-5375-8889-ed0e619d9495
-- title:
--   Appendix B two-entropy bound (p. 5): $\mathcal D^{\leftarrow}\le f(b)-f(a+b-1)+f[(2a+b-1)/(1+b)]$ for separable CMs
-- statement:
--   1. Every physical separable two-mode CM with $a=\sqrt{\det\alpha}$, $b=\sqrt{\det\beta}$ satisfies $\mathcal D^{\leftarrow}(\sigma)\le f(b)-f(a+b-1)+f\!\left[\frac{2a+b-1}{1+b}\right]$.
--   2. For $a,b\ge1$, the squeezed thermal CM $\mathrm{std}(a,b,\sqrt{(a-1)(b-1)},\sqrt{(a-1)(b-1)})$ is physical and separable, has invariants $(A,B,C,D)=(a^2,b^2,1-a-b+ab,(a+b-1)^2)$, and its discord equals this bound.
--   3. For every $b\ge1$ the bound is a monotonically increasing function of $a\ge1$.
--   4. $\frac{b-1}{2}\log\frac{b+1}{b-1}$ is an increasing function of $b\ge1$.
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - reading: entangled / separable two-mode Gaussian state → IsEntangled σ :⇔ ν̃₋ < 1, IsSeparable σ :⇔ ν̃₋ ≥ 1, ν̃₋ computed from the invariants with C ↦ −C; reason: the paper's own criterion on p. 2 (Simon [15]); no convex-hull separability predicate is used
--   - reading: D(a², b², 1 − a − b + ab, (a + b − 1)²), the discord as a function of the four invariants (App. B 'slimmed notation') → the discord of the explicit separable squeezed thermal CM c = d = √((a − 1)(b − 1)), whose invariants are stated; reason: the CM with these invariants is the one the appendix constructs (C = 1 − √A − √B + √AB, d = c); the discord depends only on the invariants
--   - encoding: 'monotonically increasing', 'increasing function' → MonotoneOn on [1, ∞); reason: non-strict monotonicity; at b = 1 the two-entropy bound is constant (0) in a
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Appendix B two-entropy bound (p. 5), p. 5

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_01.hex_68.Def_AdessoDattaDiscord_Families

open Matrix

namespace AdessoDattaDiscord

/-- Appendix B two-entropy bound (arXiv:1003.4979v2, p. 5). (i) Every physical separable two-mode CM
with `a = √det α`, `b = √det β` has `D← ≤ f(b) − f(a + b − 1) + f[(2a + b − 1)/(1 + b)]`; (ii) this is
the discord of the separable squeezed thermal CM `c = d = √((a − 1)(b − 1))`, whose invariants are
`(a², b², 1 − a − b + ab, (a + b − 1)²)`; (iii) the bound is monotonically increasing in `a`;
(iv) `[(b − 1)/2] log[(b + 1)/(b − 1)]` is an increasing function of `b`. -/
theorem separable_two_entropy :
    (∀ σ : CM 2, IsPhysical σ → IsSeparable σ →
      gaussianDiscord σ ≤ sepTwoEntropyBound (Real.sqrt (invA σ)) (Real.sqrt (invB σ))) ∧
    (∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      IsPhysical (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))) ∧
      IsSeparable (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))) ∧
      invA (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))) = a ^ 2 ∧
      invB (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))) = b ^ 2 ∧
      invC (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))) =
        1 - a - b + a * b ∧
      invD (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))) =
        (a + b - 1) ^ 2 ∧
      gaussianDiscord (std a b (Real.sqrt ((a - 1) * (b - 1))) (Real.sqrt ((a - 1) * (b - 1)))) =
        sepTwoEntropyBound a b) ∧
    (∀ b : ℝ, 1 ≤ b → MonotoneOn (fun a => sepTwoEntropyBound a b) (Set.Ici 1)) ∧
    MonotoneOn sepBound (Set.Ici 1) := by sorry

end AdessoDattaDiscord
