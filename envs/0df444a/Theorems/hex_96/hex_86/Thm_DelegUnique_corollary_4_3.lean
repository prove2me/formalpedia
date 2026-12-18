-- Prove2me | Theorems.hex_96.hex_86.Thm_DelegUnique_corollary_4_3
-- name    : DelegUnique.corollary_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:51.651756+00:00
-- url     : https://prove2.me/theorems/9686c00f-0af5-5908-a742-4c22eddab157
-- title:
--   Corollary 4.3 — a strictly socially concave game has a unique CCE
-- statement:
--   For every strictly socially concave game ($A_i = K_i$ nonempty compact convex subsets of $\mathbb R^d$, strictly concave welfare on $A$, each $u_i$ continuous on $A$ and convex in $a_{-i}$ for fixed $a_i$) there is a pure Nash equilibrium $a^*$, and the CCE (Borel probability measures on $A$) are exactly $\{\delta_{a^*}\}$. No differentiability is assumed.
--
--   Differences from the source:
--   - reading: 'has a unique CCE' → there is a pure Nash equilibrium a* and measCCE = {Measure.dirac a*}; reason: existence is part of the claim (the text takes the equilibrium from Rosen 1965) and the text identifies the CCE with the pure equilibrium
--   - encoding: A_i ⊆ ℝ^d, Borel probability measures on A → K i ⊆ Fin d → ℝ (sup-norm product topology), action types the subtypes K i with the restricted Borel σ-algebra, profiles with the product σ-algebra; reason: same convexity, compactness, continuity and Borel sets on a finite product
--   - encoding: u_i(a_i, a_{-i}) convex in a_{-i} → for each z ∈ K_i, x ↦ U_i(z, x_{-i}) is convex on ∏_j K_j; reason: the function does not depend on x_i, so this is convexity in a_{-i}
--   - generalization: the standing assumption |A_i| ≥ 2 (p. 7) → each K_i is only required to be nonempty (a one-point K_i is allowed); reason: the assumption only avoids trivialities; nonemptiness is needed for profiles to exist; the Lean statement specializes to the source's case
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Corollary 4.3, p. 26

import Mathlib
import Definitions.hex_6b.hex_d1.Def_DelegUnique_measCCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
import Definitions.hex_0a.hex_83.Def_DelegUnique_IsStrictlySociallyConcave
open MeasureTheory

namespace DelegUnique

/-- **Corollary 4.3** (arXiv:2602.21470v1, p. 26). A strictly socially concave game has a unique CCE:
there is a pure Nash equilibrium `a*` and the Borel probability measures on `A = ∏_i A_i` that are
CCE are exactly `δ_{a*}`. -/
theorem corollary_4_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (K : ι → Set (Fin d → ℝ)) (U : ι → (ι → Fin d → ℝ) → ℝ) (hU : IsStrictlySociallyConcave K U) :
    ∃ aStar : ∀ i, K i, IsPureNE (restrictGame K U) aStar ∧
      measCCE (restrictGame K U) = {Measure.dirac aStar} := by sorry

end DelegUnique
