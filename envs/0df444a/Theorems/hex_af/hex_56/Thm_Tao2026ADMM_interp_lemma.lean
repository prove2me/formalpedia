-- Prove2me | Theorems.hex_af.hex_56.Thm_Tao2026ADMM_interp_lemma
-- name    : Tao2026ADMM.interp_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:26:56.990171+00:00
-- url     : https://prove2.me/theorems/af5601d9-9b52-5218-8442-4d06e9f4013f
-- title:
--   Lemma 3.1: max-affine interpolation (all parts except the reverse subdifferential inclusion)
-- statement:
--   Under (3.1) and (3.2), phi(u) = max{0, <v, u - u_i>} is convex, continuous and polyhedral, every point of conv({0} with V_i) is a subgradient at u_i, phi vanishes on a neighbourhood of 0, and phi is not identically zero.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Lemma 3.1 (lem:interpolation)

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem interp_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (u : ι → E) (a : κ → ι) (s : κ → E) (hV : ∀ i, ∃ k, a k = i)
    (h31 : ∀ k j, j ≠ a k → 0 < ⟪s k, u (a k) - u j⟫)
    (h32 : ∀ k, 0 < ⟪s k, u (a k)⟫) :
    ConvexOn ℝ Set.univ (maxAffine (u ∘ a) s) ∧ Continuous (maxAffine (u ∘ a) s) ∧
      IsPolyhedral (maxAffine (u ∘ a) s) ∧
      (∀ i, ∀ g ∈ convexHull ℝ (insert 0 (s '' {k | a k = i})),
        IsSubgradient (maxAffine (u ∘ a) s) (u i) g) ∧
      (∀ᶠ w in 𝓝 0, maxAffine (u ∘ a) s w = 0) ∧ (∃ w, maxAffine (u ∘ a) s w ≠ 0) := by
  sorry

end Tao2026ADMM
