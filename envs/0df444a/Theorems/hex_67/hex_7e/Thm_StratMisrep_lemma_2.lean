-- Prove2me | Theorems.hex_67.hex_7e.Thm_StratMisrep_lemma_2
-- name    : StratMisrep.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:37.748307+00:00
-- url     : https://prove2.me/theorems/677e2e0b-174b-5b89-93ed-2f904bdb1411
-- title:
--   Lemma 2 — implementable iff interim feasible and (IC): $U'\in[0,\eta]$, $U\le Q$, $U'=\eta$ where $U<Q$ (corrected: right derivative in (3))
-- statement:
--   An interim allocation–utility profile $(\mathbf Q, \mathbf U)$ with monotone $\mathbf Q$ is implementable by a non-coordination mechanism if and only if $\mathbf Q$ is interim feasible (Definition 1) and, for every agent $i$ and type $\theta_i$:
--   (1) $U_i'(\theta_i) \in [0, \eta]$; (2) $U_i(\theta_i) \le Q_i(\theta_i)$; (3) $U_i'(\theta_i) = \eta$ if $U_i(\theta_i) < Q_i(\theta_i)$, where $U_i'$ in (3) is the right derivative and (3) is required for $\theta_i < \bar\theta$.
--
--   Differences from the source:
--   - correction: (3) U′ᵢ(θᵢ) = η if Uᵢ(θᵢ) < Qᵢ(θᵢ), with U′ any subgradient or the left and right derivative (footnote 7) → (3) with the right derivative only, for θᵢ ∈ [θ̲, θ̄); reason: with the left derivative the 'only if' direction fails: n = 2, k = 1, F uniform on [0,1], η = 1, Q = ½·1[θ ≥ ½], U = 0 on [0,½] and min{θ − ½, ½} above is implementable (signal θ + (Q − U)/η, ex-post rule giving ½ to each agent with type ≥ ½), yet U(½) = 0 < Q(½) = ½ with left derivative 0; likewise a jump of Q at θ̄ alone gives U(θ̄) < Q(θ̄) with no right derivative and left derivative 0; the proof of 'only if' (p. 23, types θ′ ∈ (θᵢ, sᵢ)) establishes exactly the right derivative
--   - reading: (1) U′ᵢ(θᵢ) ∈ [0, η] for every type → Uᵢ nondecreasing and η-Lipschitz on Θ; reason: footnote 7 (subgradient or one-sided derivatives); for the continuous Uᵢ this is what a derivative bound at every point means
--   - encoding: direct non-coordination mechanism (s̃, y), expectations over θ₋ᵢ → measurable deterministic recommendations s̃ᵢ : Θ → ℝ₊ and a measurable X-valued allocation rule; E_{θ₋ᵢ} as the integral over the profile law Fⁿ with coordinate i replaced; reason: the definition on pp. 7–8; measurability is what makes the expectations defined; the i-th draw integrates out against a probability measure
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 2, p. 9

import Mathlib
import Definitions.hex_01.hex_60.Def_StratMisrep_Mechanism
import Definitions.hex_62.hex_87.Def_StratMisrep_InterimFeasible
import Definitions.hex_ab.hex_03.Def_StratMisrep_ICcond

namespace StratMisrep

/-- **Lemma 2** (arXiv:2603.04173v1, Lemma 2, p. 9; corrected: (3) with the right derivative).
An interim allocation–utility profile `(𝐐, 𝐔)` with monotone `𝐐` is implementable by a
non-coordination mechanism if and only if `𝐐` is interim feasible (Definition 1) and for every
agent `i` and type `θᵢ`: (1) `U′ᵢ(θᵢ) ∈ [0, η]`; (2) `Uᵢ(θᵢ) ≤ Qᵢ(θᵢ)`; (3) `U′ᵢ(θᵢ) = η` if
`Uᵢ(θᵢ) < Qᵢ(θᵢ)`.

**Formalization Note** (1)–(3) are `ICcond` (monotone and `η`-Lipschitz; (3) with the right
derivative, for `θᵢ < θ̄`). With the left derivative (3) fails: `n = 2`, `k = 1`, `F` uniform on
`[0, 1]`, `η = 1`, `Q = ½·1[θ ≥ ½]`, `U = 0` on `[0, ½]` and `U = min{θ − ½, ½}` above is
implementable, yet `U(½) < Q(½)` while the left derivative of `U` at `½` is `0`. -/
theorem lemma_2 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (Q U : Fin n → ℝ → ℝ) (hQ : ∀ i, MonotoneOn (Q i) (Set.Icc D.lo D.hi)) :
    Implementable D η k Q U ↔ InterimFeasible D n k Q ∧ ∀ i, ICcond D η (Q i) (U i) := by sorry

end StratMisrep
