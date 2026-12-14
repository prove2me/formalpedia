-- Prove2me | Theorems.hex_a2.hex_42.Thm_SymBreakQGT_lemma_J_43
-- name    : SymBreakQGT.lemma_J_43
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:11.426303+00:00
-- url     : https://prove2.me/theorems/a2424e29-f017-5baa-b0db-6a0d27e70aef
-- title:
--   Lemma J.43 — trace bound by a spanning family of eigenvectors: Tr K ≤ Σ k_i
-- statement:
--   **Lemma J.43** (arXiv:2609.11926v3, SM p. 94). Let `V` be a finite-dimensional Hilbert space, `K` a
--   positive operator on `V`, and `{e_i}_{i=1}^m` a spanning family of nonzero eigenvectors of `K`,
--   `K e_i = k_i e_i`. Then `Tr(K) ≤ Σ_i k_i` (J.296).
--
--   Differences from the source:
--   - encoding: a positive operator on a finite-dimensional Hilbert space → a PSD matrix on ℂ^V; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.43, SM p. 84 (PDF 94)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.43** (arXiv:2609.11926v3, SM p. 94). Let `V` be a finite-dimensional Hilbert space, `K` a
positive operator on `V`, and `{e_i}_{i=1}^m` a spanning family of nonzero eigenvectors of `K`,
`K e_i = k_i e_i`. Then `Tr(K) ≤ Σ_i k_i` (J.296). -/
theorem lemma_J_43 {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℂ) (hK : K.PosSemidef)
    (m : ℕ) (ev : Fin m → V → ℂ) (k : Fin m → ℝ) (hne : ∀ i, ev i ≠ 0)
    (heig : ∀ i, K *ᵥ ev i = (k i : ℂ) • ev i) (hspan : Submodule.span ℂ (Set.range ev) = ⊤) :
    K.trace.re ≤ ∑ i, k i := by sorry

end SymBreakQGT
