-- Prove2me | Theorems.hex_4a.hex_f0.Thm_CloningCopy_lemma_S7
-- name    : CloningCopy.lemma_S7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:02.667354+00:00
-- url     : https://prove2.me/theorems/4af0d6e4-aa50-5ec1-a101-471bd57a35f9
-- title:
--   Lemma S7 — component-map bound $\le\prod_{i=l+1}^d\frac{\lambda_1+i+M-2}{\lambda_1+i+2M-2}$
-- statement:
--   Let $1\le l\le d$ and $M\ge1$. For partitions $\lambda\vdash_lN$ and $\mu\vdash_lN+M$, a length-$d$ staircase $\nu$ and an isometric $\mathrm U(d)$-intertwiner $U:V^d_\mu\to V^d_\lambda\otimes V^d_\nu$,
--
--   $$\frac{\dim V^d_\lambda}{\dim V^d_\mu\,\dim V^l_\lambda}\operatorname{Tr}\!\big(U^\dagger(P^{d,l}_\lambda\otimes I_{V^d_\nu})UP^{d,l}_\mu\big)\le\prod_{i=l+1}^{d}\frac{\lambda_1+i+M-2}{\lambda_1+i+2M-2}\qquad(\text{S42})$$
--
--   (the empty product, $l=d$, is $1$).
--
--   Differences from the source:
--   - encoding: M implicit (the number of additional copies) → binder M ≥ 1; reason: standing assumption 'M additional copies'; it only excludes M = 0, where for N = 0 and l = 1 the factor i = 2 of the printed product is 0/0
--   - encoding: partitions λ ⊢_l N, µ ⊢_l N + M (identified up to trailing zeros) → Young diagrams L, Mu with L.card = N, Mu.card = N + M and at most l rows, read as length-d staircases by ofDiagram (zeros appended); λ_1 = L.rowLen 0; reason: Definition S5 identifies partitions that differ by trailing zeros; same objects
--   - encoding: Weyl module V^d_κ of a length-d staircase κ (defined in Refs. [4, 6]), with GT-adapted projectors → CloningCopy.WeylModule κ: the published Schur module of the partition κ + m(κ)·1 (m(κ) = max_i max(0, −κ_i)) in its orthonormal basis, with U(d) acting by det^{−m(κ)} · A^{⊗cells}; P^{d,l}, Q_{κ,q} as orthogonal projectors onto the U(d−l)-fixed and weight-q subspaces; E^{i,j}_κ = d/dt φ_κ(I + t|i⟩⟨j|) at t = 0; 0-based indices; reason: a unitary representation isomorphic to the paper's V^d_κ (same highest weight, z·I acts by z^{|κ|} as in (S4)); the projectors are the paper's in the GT convention (S91), (S111); every statement quantifies over all isometric intertwiners, so it is invariant under unitary change of model
--   - encoding: Tr(U†(P ⊗ I)UP) → real part of the trace of U† ∘ (P ⊗ id) ∘ U ∘ P; dimensions are finranks cast to ℝ; reason: the trace is real (equal to ‖(P⊗I)UP‖²_HS); same value
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Lemma S7, p. 6

import Mathlib
import Definitions.hex_52.hex_09.Def_CloningCopy_Weyl

noncomputable section

open MixedCloning.Optimal
open scoped TensorProduct

namespace CloningCopy

attribute [local instance] Classical.propDecidable

/-- Lemma S7 (Supplemental Material, p. 6; PDF 12): for partitions `λ ⊢_l N`, `μ ⊢_l N + M` with
`1 ≤ l ≤ d`, a length-`d` staircase `ν` and an isometric `U(d)`-intertwiner `U : V^d_μ → V^d_λ ⊗ V^d_ν`,
`dim V^d_λ / (dim V^d_μ · dim V^l_λ) · Tr(U†(P^{d,l}_λ ⊗ I)U P^{d,l}_μ)
  ≤ ∏_{i=l+1}^{d} (λ_1 + i + M − 2)/(λ_1 + i + 2M − 2)`. -/
theorem lemma_S7 (d l N M : ℕ) (hl : 1 ≤ l) (hld : l ≤ d) (hM : 1 ≤ M)
    (L Mu : YoungDiagram) (hL : L.card = N) (hLh : L.colLen 0 ≤ l)
    (hMu : Mu.card = N + M) (hMuh : Mu.colLen 0 ≤ l) (nu : Staircase d)
    (U : WeylModule (ofDiagram d Mu) →ₗ[ℂ] WeylModule (ofDiagram d L) ⊗[ℂ] WeylModule nu)
    (hU : IsIsometricIntertwiner (ofDiagram d Mu) (ofDiagram d L) nu U) :
    (weylDim (ofDiagram d L) : ℝ) /
        ((weylDim (ofDiagram d Mu) : ℝ) * (weylDim (ofDiagram l L) : ℝ)) *
      (LinearMap.trace ℂ (WeylModule (ofDiagram d Mu))
        (LinearMap.adjoint (𝕜 := ℂ) (E := WeylModule (ofDiagram d Mu))
            (F := WeylModule (ofDiagram d L) ⊗[ℂ] WeylModule nu) U ∘ₗ
          TensorProduct.map (branchProj (ofDiagram d L) (l))
            (LinearMap.id : WeylModule nu →ₗ[ℂ] WeylModule nu) ∘ₗ
          U ∘ₗ branchProj (ofDiagram d Mu) (l))).re ≤
      ∏ i ∈ Finset.Icc (l + 1) d,
        ((L.rowLen 0 : ℝ) + i + M - 2) / ((L.rowLen 0 : ℝ) + i + 2 * M - 2) := by sorry

end CloningCopy
