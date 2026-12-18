-- Prove2me | Theorems.hex_7f.hex_ca.Thm_RightEntanglement_lemma_5
-- name    : RightEntanglement.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:53.269886+00:00
-- url     : https://prove2.me/theorems/7fca083a-bc9e-5d09-8a5a-30da9daef2ae
-- title:
--   Lemma 5 — clique-partition bound $M\le q$ and the structure (28) of codes attaining it
-- statement:
--   Suppose the vertex set of $H$ is partitioned into $q$ cliques $C_z$ (given by a labelling $V(H)\to\{1,\dots,q\}$ whose fibres are cliques). Every code satisfying (8) has $M\le q$. If $M=q$, let $\sigma_{i,z}:=\sum_{v\in C_z}\beta^i_v$ and $P_{i,z}:=\operatorname{supp}(\sigma_{i,z})$, the support projection. Then
--   $$\sigma_{i,z}=\rho P_{i,z}=P_{i,z}\rho,\qquad\sum_iP_{i,z}=I,\qquad\sum_zP_{i,z}=I,\qquad(28)$$
--   and the projections in each row and each column of $(P_{i,z})$ are pairwise orthogonal.
--
--   Differences from the source:
--   - generalization: V(H) partitioned into q cliques → a labelling part : V → Fin q whose fibres are cliques; a fibre may be empty; reason: a partition into q (nonempty) cliques is such a labelling; an empty block only makes M = q impossible, so the conclusions are unchanged
--   - encoding: P_{i,z} := supp(σ_{i,z}) → the conclusions are stated for every family P with `IsSuppProj (σ i z) (P i z)` (Hermitian idempotent, P σ = σ, ker σ ⊆ ker P); reason: the support projection exists and is the unique such P
--   - encoding: a common finite-dimensional Hilbert space → ℂ^ι for a finite type ι; reason: same instances
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Lemma 5, p. 14

import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError

open scoped ComplexOrder

namespace RightEntanglement

/-- Lemma 5 (saturation of the clique-partition bound), arXiv:2610.06512v1, p. 14. Suppose the
vertex set of `H` is partitioned into `q` cliques `C_z = {v | part v = z}`. Every code satisfying
(8) has `M ≤ q`. If `M = q`, let `σ_{i,z} = ∑_{v ∈ C_z} β^i_v` and `P_{i,z}` its support projection.
Then `σ_{i,z} = ρ P_{i,z} = P_{i,z} ρ`, `∑_i P_{i,z} = I`, `∑_z P_{i,z} = I` (28), and the projections
in each row and each column of `(P_{i,z})` are pairwise orthogonal. -/
theorem lemma_5 {V : Type} [Fintype V] (H : SimpleGraph V) (q : ℕ) (part : V → Fin q)
    (hclique : ∀ v w, part v = part w → v ≠ w → H.Adj v w)
    {M : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (β : Fin M → V → Matrix ι ι ℂ) (hcode : IsCode H ρ β) :
    M ≤ q ∧
      (M = q → ∀ P : Fin M → Fin q → Matrix ι ι ℂ,
        (∀ i z, IsSuppProj (∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v) (P i z)) →
        (∀ i z, (∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v) = ρ * P i z ∧
          (∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v) = P i z * ρ) ∧
        (∀ z, ∑ i, P i z = 1) ∧ (∀ i, ∑ z, P i z = 1) ∧
        (∀ z i j, i ≠ j → P i z * P j z = 0) ∧ (∀ i z w, z ≠ w → P i z * P i w = 0)) := by sorry

end RightEntanglement
