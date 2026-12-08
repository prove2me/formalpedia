-- Prove2me | Theorems.hex_4b.hex_39.Thm_FoxmanQFT_lemma_2_9
-- name    : FoxmanQFT.lemma_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:58.183909+00:00
-- url     : https://prove2.me/theorems/4b398e74-55e3-58ee-b999-43d1809ef80a
-- title:
--   Lemma 2.9 — expansion in the dual basis
-- statement:
--   Let $A$ be a $\mathbb C$-algebra with basis $\mathcal B(A)=\{a\}$, let $\tau:A\to\mathbb C$ be linear and let $\{a^*\}$ be a dual family, $\langle a_i^*,a_j\rangle_\tau=\tau(a_i^*a_j)=\delta_{ij}$ (Definition 2.8). Then every $x\in A$ satisfies
--   $$x=\sum_{a\in\mathcal B(A)}\langle a^*,x\rangle_\tau\,a .$$
--   This is the expansion used to identify the Fourier basis (Theorem 2.11).
--
--   Differences from the source:
--   - generalization: τ a nondegenerate trace form (Definitions 2.6, 2.8) → any linear functional τ for which a dual family exists; reason: the identity uses only the duality; it specializes to the paper's trace forms
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 2.9, p. 16

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

namespace FoxmanQFT

/-- Lemma 2.9 (arXiv:2605.05337v2, p. 16, Eq. (2.5)): if `{a*}` is the dual basis of the basis
`B(A) = {a}` with respect to `τ` (`⟨a_i*, a_j⟩_τ = τ(a_i* a_j) = δ_{ij}`, Definition 2.8), then
every `x ∈ A` is `x = Σ_{a ∈ B(A)} ⟨a*, x⟩_τ a`. -/
theorem lemma_2_9 {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (bs : ι → A)
    (hdual : ∀ i j : ι, τ (bs i * b j) = if i = j then 1 else 0) (x : A) :
    x = ∑ a : ι, τ (bs a * x) • b a := by sorry

end FoxmanQFT
