-- Prove2me | Theorems.hex_5c.hex_6b.Thm_AutLimits_proposition_10
-- name    : AutLimits.proposition_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:42.057576+00:00
-- url     : https://prove2.me/theorems/5c6ba0e9-85ec-5189-b126-a5b39977b4b2
-- title:
--   Proposition 10 (p. 63) — List of large maximal subgroups of the binary symplectic group
-- statement:
--   **Proposition 10** (arXiv:2609.19250v1, p. 63). For every k ≥ 3, every large maximal subgroup M of Sp(2k,F2) (maximal, with |M|³ ≥ |Sp(2k,F2)|) is one of the types of Table V: a parabolic P_r(2k,F2) (1 ≤ r ≤ k); a stabilizer Sp(2r,F2) × Sp(2k−2r,F2) of a nondegenerate 2r-subspace (1 ≤ r < k/2); Sp(2m,F2) ≀ S2 (k = 2m, m ≥ 2); Sp(2m,F2) ≀ S3 (k = 3m, m ≥ 2); Sp(2m,F4) ⋊ C2 (k = 2m, m ≥ 2); Sp(2m,F8) ⋊ C3 (k = 3m, m ≥ 1); O+(2k,F2); O−(2k,F2); or, only in the listed dimensions, G2(2) ≅ PSU3(3) ⋊ C2 (Sp(6,F2)), S10 (Sp(8,F2)), S14 (Sp(12,F2)), S18 (Sp(16,F2)), S22 (Sp(20,F2)).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - reading: "is one of the types in Table V" → M is the stabilizer of a totally isotropic r-space (1 ≤ r ≤ k), the stabilizer of a nondegenerate 2r-space (1 ≤ r < k/2), the stabilizer of an orthogonal decomposition into 2 (k = 2m, m ≥ 2) or 3 (k = 3m, m ≥ 2) isometric nondegenerate subspaces, conjugate to O₊(2k,F₂) or O₋(2k,F₂), or abstractly isomorphic to Sp(2m,F₄) ⋊ Gal(F₄/F₂) (k = 2m, m ≥ 2), Sp(2m,F₈) ⋊ Gal(F₈/F₂) (k = 3m, m ≥ 1), G₂(2) (k = 3), S₁₀ (k = 4), S₁₄ (k = 6), S₁₈ (k = 8), S₂₂ (k = 10); reason: declared reading (captain brief rule 7); C₂ = Gal(F₄/F₂) and C₃ = Gal(F₈/F₂) act by field automorphisms
--   - encoding: "maximal", "large" → IsCoatom M (in the subgroup lattice), IsLarge M (proper, |M|³ ≥ |Sp(2k,F₂)|); reason: Definition 42
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 10, p. 63

import Mathlib
import Definitions.hex_6b.hex_e6.Def_AutLimits_Aschbacher

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 10** (large maximal subgroups of the binary symplectic group;
arXiv:2609.19250v1, p. 63, Table V). For `k ≥ 3`, a large maximal subgroup `M` of `Sp(2k, F₂)` is
one of the types of Table V:
* (C₁) a parabolic `P_r(2k, F₂)`, the stabilizer of a totally isotropic `r`-subspace, `1 ≤ r ≤ k`;
* (C₁) `Sp(2r, F₂) × Sp(2k - 2r, F₂)`, the stabilizer of a nondegenerate `2r`-subspace,
  `1 ≤ r < k/2`;
* (C₂) `Sp(2m, F₂) ≀ S₂` (`k = 2m`, `m ≥ 2`) or `Sp(2m, F₂) ≀ S₃` (`k = 3m`, `m ≥ 2`), the
  stabilizer of an orthogonal decomposition into 2 or 3 isometric nondegenerate subspaces;
* (C₃) `Sp(2m, F₄) ⋊ C₂` (`k = 2m`, `m ≥ 2`) or `Sp(2m, F₈) ⋊ C₃` (`k = 3m`, `m ≥ 1`), up to
  isomorphism (the cyclic groups acting by field automorphisms);
* (C₈) conjugate to `O₊(2k, F₂)` or `O₋(2k, F₂)`;
* (S) isomorphic to `PSU₃(3) ⋊ C₂ ≅ G₂(2)` (only `k = 3`), `S₁₀` (only `k = 4`), `S₁₄` (only
  `k = 6`), `S₁₈` (only `k = 8`), `S₂₂` (only `k = 10`). -/
theorem proposition_10 (k : ℕ) (hk : 3 ≤ k) (M : Subgroup (Sp (Fin k))) (hmax : IsCoatom M)
    (hlarge : IsLarge M) :
    (∃ (r : ℕ) (W : Submodule (ZMod 2) (BVec (Fin k))), 1 ≤ r ∧ r ≤ k ∧ IsTotallyIsotropic W ∧
      Module.finrank (ZMod 2) W = r ∧ M = stabSp (W : Set (BVec (Fin k)))) ∨
    (∃ (r : ℕ) (W : Submodule (ZMod 2) (BVec (Fin k))), 1 ≤ r ∧ 2 * r < k ∧ IsNondegSubspace W ∧
      Module.finrank (ZMod 2) W = 2 * r ∧ M = stabSp (W : Set (BVec (Fin k)))) ∨
    (∃ m : ℕ, k = 2 * m ∧ 2 ≤ m ∧ IsDecompStabilizer 2 M) ∨
    (∃ m : ℕ, k = 3 * m ∧ 2 ≤ m ∧ IsDecompStabilizer 3 M) ∨
    (∃ m : ℕ, k = 2 * m ∧ 2 ≤ m ∧ Nonempty (M ≃* SpSemiGal (GaloisField 2 2) m)) ∨
    (∃ m : ℕ, k = 3 * m ∧ 1 ≤ m ∧ Nonempty (M ≃* SpSemiGal (GaloisField 2 3) m)) ∨
    ConjEq ⊤ M (Oplus k) ∨ ConjEq ⊤ M (Ominus k) ∨
    (k = 3 ∧ Nonempty (M ≃* G2two)) ∨
    (k = 4 ∧ Nonempty (M ≃* Equiv.Perm (Fin 10))) ∨
    (k = 6 ∧ Nonempty (M ≃* Equiv.Perm (Fin 14))) ∨
    (k = 8 ∧ Nonempty (M ≃* Equiv.Perm (Fin 18))) ∨
    (k = 10 ∧ Nonempty (M ≃* Equiv.Perm (Fin 22))) := by sorry

end AutLimits
