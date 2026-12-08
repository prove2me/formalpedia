-- Prove2me | Theorems.hex_62.hex_b4.Thm_AdessoDattaDiscord_optimal_measurements
-- name    : AdessoDattaDiscord.optimal_measurements
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:10.583264+00:00
-- url     : https://prove2.me/theorems/62b471b5-1120-5a1a-b98d-f664f76f83f2
-- title:
--   Optimal Gaussian measurements (pp. 2-3): homodyne in the second case, squeezed seeds in the first, heterodyne for $d=\pm c$ (corrected: strict first case)
-- statement:
--   Let $\sigma=\mathrm{std}(a,b,c,d)$ be a physical standard-form CM with $c\ge|d|$ and invariants $A,B,C,D$.
--
--   1. If $(D-AB)^2>(1+B)C^2(A+D)$ (second case of Eq. (4)), then $E^{\min}=E(0,0)=\lim_{\lambda\to0^+}E(\lambda,0)$: the homodyne limit attains the infimum of $\det\varepsilon$.
--   2. If $(D-AB)^2<(1+B)C^2(A+D)$, then some finite squeezed pure seed $R(\theta)\,\mathrm{diag}\{\lambda,1/\lambda\}R^T(\theta)$, $\lambda>0$, attains $\det\varepsilon=E^{\min}$.
--   3. Squeezed thermal CMs ($d=\pm c$) satisfy the first case, $(D-AB)^2\le(1+B)C^2(A+D)$.
--   4. For them the heterodyne seed $\sigma_0=\mathbb 1$ attains $\det\varepsilon=E^{\min}$.
--
--   Differences from the source:
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - correction: Eq. (4): first branch [2C² + (−1+B)(−A+D) + 2|C|√(…)]/(−1+B)², which reads 0/0 at B = 1 → Emin A B C D := A when B = 1, Eq. (4) as printed for B ≠ 1; reason: boundary convention; evidence: for a physical CM, B = 1 forces γ = 0 (β is then a pure one-mode CM and σ ≥ 0 with σ+iΩ ≥ 0 decouples), so C = 0, D = A and ε = α for every seed, det ε = A; the first-branch condition holds as 0 ≤ 0. Excluded cases: none
--   - reading: 'homodyne measurements (projections onto infinitely squeezed states, λ = 0) on B minimize the conditional entropy of A' → E^min = E(0, 0) = lim_{λ→0⁺} E(λ, 0), stated for det ε; reason: λ = 0 is a limit of pure seeds, not a state; f(√·) is strictly increasing on [1, ∞), so minimizing the conditional entropy is minimizing det ε
--   - correction: the first case of Eq. (4), (D − AB)² ≤ (1 + B)C²(A + D), 'corresponds to … projection of mode B onto a squeezed state with unbalanced, finite variances' → attainment by a finite seed (λ > 0) stated for the strict inequality (D − AB)² < (1 + B)C²(A + D); reason: on the boundary of the case condition δ = 0 (numerically the case condition ⇔ δ ≥ 0 on 95222 random physical CMs), so λ₂ = 0 there and the paper's own analysis gives the homodyne boundary value E(0, 0), not a finite squeezing; excluded cases: the equality set (D − AB)² = (1 + B)C²(A + D), where both branches of Eq. (4) agree
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Optimal Gaussian measurements (pp. 2-3), p. 2

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_46.hex_75.Def_AdessoDattaDiscord_Emin

open Matrix Filter Topology

namespace AdessoDattaDiscord

/-- Optimal Gaussian measurements (arXiv:1003.4979v2, pp. 2-3; corrected at the case boundary).
For a physical standard-form CM `σ = std a b c d` with `c ≥ |d|`: (i) in the second case of
Eq. (4), `E^min = E(0, 0) = lim_{λ→0⁺} E(λ, 0)` (homodyne limit); (ii) in the interior of the
first case, `E^min` is attained by a finite squeezed pure seed `R(θ)diag{λ, 1/λ}Rᵀ(θ)`, `λ > 0`;
(iii) squeezed thermal CMs (`d = ±c`) satisfy the first case; (iv) for them the heterodyne seed
`σ₀ = 𝟙` attains `E^min`. -/
theorem optimal_measurements (a b c d : ℝ) (hphys : IsPhysical (std a b c d)) (hcd : |d| ≤ c) :
    ((1 + invB (std a b c d)) * invC (std a b c d) ^ 2 * (invA (std a b c d) + invD (std a b c d)) <
        (invD (std a b c d) - invA (std a b c d) * invB (std a b c d)) ^ 2 →
      EminCM (std a b c d) = Estd a b c d 0 0 ∧
      Tendsto (fun l => Estd a b c d l 0) (𝓝[>] 0) (𝓝 (EminCM (std a b c d)))) ∧
    ((invD (std a b c d) - invA (std a b c d) * invB (std a b c d)) ^ 2 <
        (1 + invB (std a b c d)) * invC (std a b c d) ^ 2 * (invA (std a b c d) + invD (std a b c d)) →
      ∃ l θ : ℝ, 0 < l ∧ (condCM (std a b c d) (squeezedSeed l θ)).det = EminCM (std a b c d)) ∧
    ((d = c ∨ d = -c) →
      (invD (std a b c d) - invA (std a b c d) * invB (std a b c d)) ^ 2 ≤
        (1 + invB (std a b c d)) * invC (std a b c d) ^ 2 * (invA (std a b c d) + invD (std a b c d))) ∧
    ((d = c ∨ d = -c) → (condCM (std a b c d) 1).det = EminCM (std a b c d)) := by sorry

end AdessoDattaDiscord
