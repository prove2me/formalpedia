-- Prove2me | Theorems.hex_93.hex_d8.Thm_CollectivityEntanglement_proposition_2
-- name    : CollectivityEntanglement.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:21.792485+00:00
-- url     : https://prove2.me/theorems/93d893d7-d5c5-5ed2-b7ed-03e1f82b1694
-- title:
--   Proposition 2 — block–block centered interaction on low-flip sectors ≤ 16J√(zz′)γ^{(2α)}_{L,L′}/n^β
-- statement:
--   For disjoint L, L' and z, z' ∈ Z≥0: ‖Π_{L,≤z}Π_{L',≤z'} H́_{L,L'} Π_{L,≤z}Π_{L',≤z'}‖ ≤ 16J√(zz')γ^{(2α)}_{L,L'}/n^β.
--
--   Differences from the source:
--   - generalization: P_i, Q_i built from the reference vectors |0⟩_i of Eq. (S.17) (top eigenvectors of the ground state’s one-site reduced states) → arbitrary unit reference vectors; no ground-state hypothesis; reason: the proof uses only that the P_i are rank-one projections (Eqs. (S.46)-(S.47) and the joint occupation basis); the paper’s choice is an instance
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 2, p. 8 (PDF 23)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 2 (Supplementary p. 8, PDF 23). For disjoint `L, L'` and `z, z' ∈ ℤ_{≥0}`:
`‖Π_{L,≤z}Π_{L',≤z'} H́_{L,L'} Π_{L,≤z}Π_{L',≤z'}‖ ≤ 16J√(zz') γ^{(2α)}_{L,L'}/n^β`, where `H́` is the
centering of a two-local `H` obeying the Kac bound (S.7)-(S.8) with respect to unit reference
vectors. -/
theorem proposition_2 (D d : ℕ) (α J μ0 : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D)
    (hd : 2 ≤ d) (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (h : TwoLocal (microDims D ℓ d)) (hh : h.IsValid) (hK : KacPairBound bc α J μ0 h)
    (e : RefVecs (microDims D ℓ d)) (he : e.IsUnit) (L L' : Finset (Site D ℓ))
    (hLL : Disjoint L L') (z z' : ℕ) :
    opNorm (piLe e L z * piLe e L' z' * (h.center e).inter L L' * piLe e L z * piLe e L' z') ≤
      16 * J * Real.sqrt ((z : ℝ) * z') * sqSum bc α μ0 L L' / (nSites D ℓ : ℝ) ^ beta D α := by sorry

end CollectivityEntanglement
