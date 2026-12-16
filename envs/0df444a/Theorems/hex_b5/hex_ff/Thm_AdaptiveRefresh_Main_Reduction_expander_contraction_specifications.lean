-- Prove2me | Theorems.hex_b5.hex_ff.Thm_AdaptiveRefresh_Main_Reduction_expander_contraction_specifications
-- name    : AdaptiveRefresh.Main.Reduction.expander_contraction_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:50:05.347608+00:00
-- url     : https://prove2.me/theorems/b5ff7749-f417-5b90-8ae1-c697f7b8daf7
-- title:
--   Contraction, union, and size bounds for expander sparsifiers
-- statement:
--   Each contracted child sparsifier preserves the corresponding contracted graph's spectral bounds. Their union preserves the global spectral bounds and does not increase the sum of the child size bounds.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_8f.hex_32.Def_AdaptiveRefresh_Main_Reduction_ContractionEnergy

set_option autoImplicit false
open SpectralSparsify.Sampling

namespace AdaptiveRefresh.Main.Reduction

theorem expander_contraction_specifications :
  (∀ {n : ℕ} {ε : ℝ} {G packed ideal : Graph}
    (hG : ValidGraph n G) (hPerm : packed.Perm ideal)
    (hSub : ReweightedSubgraph n G ideal) (hSpec : SpectralApprox n ε G ideal),
    ReweightedSubgraph n G packed ∧ SpectralApprox n ε G packed ∧ packed.length = ideal.length) ∧
  (∀ {n : ℕ} {ε : ℝ} (p : ExpanderPiece)
    (hp : ∀ k ∈ p.parent, k < n) {G H : Graph}
    (hG : ValidGraph p.parent.length G) (hContract : ValidGraph n (contractPiece p G))
    (hSub : ReweightedSubgraph p.parent.length G H)
    (hSpec : SpectralApprox p.parent.length ε G H),
    ReweightedSubgraph n (contractPiece p G) (contractPiece p H) ∧
      SpectralApprox n ε (contractPiece p G) (contractPiece p H)) ∧
  (∀ {n : ℕ} {ε : ℝ} {G : Graph}
    (hG : ValidGraph n G) (pieces : List (ExpanderPiece × Graph))
    (hpartition : (pieces.flatMap fun item => contractPiece item.1 item.1.live).Perm G)
    (hPieces : ∀ item ∈ pieces,
      (∀ k ∈ item.1.parent, k < n) ∧ ValidGraph item.1.parent.length item.1.live ∧
      ReweightedSubgraph item.1.parent.length item.1.live item.2 ∧
      SpectralApprox item.1.parent.length ε item.1.live item.2),
    ReweightedSubgraph n G (pieces.flatMap fun item => contractPiece item.1 item.2) ∧
      SpectralApprox n ε G (pieces.flatMap fun item => contractPiece item.1 item.2)) ∧
  (∀ {A : ℝ} (pieces : List (ExpanderPiece × Graph))
    (hSize : ∀ item ∈ pieces, (item.2.length : ℝ) ≤ A * item.1.parent.length),
    ((pieces.flatMap fun item => contractPiece item.1 item.2).length : ℝ) ≤
      A * ((pieces.map fun item => item.1.parent.length).sum : ℝ)) ∧
  (∀ {n T : ℕ} {φ ρ : ℝ}
    (graphs : ℕ → Graph) (u v : Fin n) (hρ : 0 ≤ ρ)
    (hStart : 0 < degree n (graphs 0) v)
    (hHigh : ∀ t ≤ T, ρ < degree n (graphs t) u)
    (hStep : ∀ t < T, degree n (graphs t) v ≤ degree n (graphs (t + 1)) v + 1)
    (hValid : ∀ t ≤ T, ExpanderInputs n φ ρ (graphs t)),
    0 < degree n (graphs T) v) := by sorry

end AdaptiveRefresh.Main.Reduction
