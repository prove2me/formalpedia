-- Prove2me | Theorems.hex_7d.hex_e8.Thm_BBAbelianDecomp_lemma_4_9
-- name    : BBAbelianDecomp.lemma_4_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:58.670097+00:00
-- url     : https://prove2.me/theorems/7de8057c-231c-58ae-a788-84f0e5836b09
-- title:
--   Lemma 4.9 — $L=\Phi^{-1}(K)$ has full rank, $\mathbb Z^m/L\cong H/(H\cap K)$, $\det L\le|G|$
-- statement:
--   Let $G$ be a finite Abelian group, $K\le G$, $d\ge1$, $b\ge0$, and $g_1,\dots,g_d,w_1,\dots,w_b\in G$. Put $m=d+b$ and $H=\langle g_1,\dots,g_d,w_1,\dots,w_b\rangle$, and let
--   $$L=\Phi^{-1}(K)=\Big\{(z,u)\in\mathbb Z^d\times\mathbb Z^b:\sum_iz_ig_i+\sum_ju_jw_j\in K\Big\}.$$
--   Then $L$ is a full-rank sublattice of $\mathbb Z^m$, $\mathbb Z^m/L\cong H/(H\cap K)$, and
--   $$\det L=|H/(H\cap K)|\le|G|.$$
--
--   The determinant gives the normalization of the lattice-point counts in Section 4.2.
--
--   **Formalization Note** "Full rank" is finite index, and $\det L$ is the index $[\mathbb Z^m:L]$ (Section 2.2).
--
--   Differences from the source: none.
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 4.9, p. 22 (PDF 22)

import Mathlib
import Definitions.hex_38.hex_ee.Def_BBAbelianDecomp_Lattice

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Lemma 4.9, p. 22 (PDF 22). For `K ≤ G`, `d ≥ 1`, `b ≥ 0`,
`g_1, …, g_d, w_1, …, w_b ∈ G` and `H = ⟨g, w⟩`, the lattice `L = Φ⁻¹(K) ⊆ ℤ^{d+b}` has full rank
(finite index), `ℤ^m/L ≅ H/(H ∩ K)`, and `det L = [ℤ^m : L] = |H/(H ∩ K)| ≤ |G|`. -/
theorem lemma_4_9 (G : Type*) [AddCommGroup G] [Finite G] (K : AddSubgroup G) (d b : ℕ)
    (hd : 1 ≤ d) (g : Fin d → G) (w : Fin b → G) :
    let L := preLattice K (Sum.elim g w)
    let H := AddSubgroup.closure (Set.range g ∪ Set.range w)
    L.FiniteIndex ∧ Nonempty (((Fin d ⊕ Fin b) → ℤ) ⧸ L ≃+ H ⧸ K.addSubgroupOf H) ∧
      L.index = Nat.card (H ⧸ K.addSubgroupOf H) ∧ L.index ≤ Nat.card G := by sorry

end BBAbelianDecomp
