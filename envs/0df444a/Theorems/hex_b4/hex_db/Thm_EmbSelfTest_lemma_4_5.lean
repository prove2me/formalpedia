-- Prove2me | Theorems.hex_b4.hex_db.Thm_EmbSelfTest_lemma_4_5
-- name    : EmbSelfTest.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:45:28.018795+00:00
-- url     : https://prove2.me/theorems/b4dbbc97-f25d-5812-a840-3f8dc0c2524b
-- title:
--   Lemma 4.5 — cyclic and separating vector for both local algebras
-- statement:
--   Let $\mathcal A_1,\mathcal A_2$ be unital C$^*$-algebras and $(\pi,H,v)$ a cyclic representation of $\mathcal A_1\otimes_{\max}\mathcal A_2$. Put $\mathcal M_1=\pi(\mathcal A_1\otimes1)$, $\mathcal M_2=\pi(1\otimes\mathcal A_2)$, and suppose $\mathcal M_i=C^*(S_i)$ where every element of $S_i$ is self-adjoint. Assume that for every generator $a\in S_1$ there is $b\in\mathcal M_2$ with $av=bv$, and for every $a\in S_2$ there is $b\in\mathcal M_1$ with $av=bv$. Then $v$ is cyclic ($\overline{\mathcal M_iv}=H$) and separating ($xv=0\Rightarrow x=0$ for $x\in\mathcal M_i$) for both $\mathcal M_1$ and $\mathcal M_2$.
--
--   Differences from the source:
--   - reading: 'M_i = C*(S_i)' and 'vice versa' → 𝓜_i = C*(S_i) for the algebras 𝓜_i just defined; every a ∈ S_2 has some b ∈ 𝓜_1 with a v = b v; reason: the paper switches from calligraphic 𝓜_i to M_i in one sentence; the proof uses 𝓜_i
--   - encoding: a cyclic representation (π, H, |v⟩) of A_1 ⊗max A_2 → a presentation IsMaxTensor ι_1 ι_2 and a unital *-homomorphism π : C → B(H) with π(C)v dense; 𝓜_i = range(π ∘ ι_i); reason: Mathlib has no ⊗max; a cyclic representation is automatically unital
--   - encoding: 'cyclic vector for 𝓜_i' (𝓜_i|v⟩ = H) → closure(𝓜_i v) = H; reason: cyclic vectors are defined by density
--   - encoding: Hilbert spaces of arbitrary dimension → Hilbert spaces (and presentations) in one fixed universe u; the statement is universe-polymorphic; reason: Lean needs a universe for the type of a Hilbert space; every universe contains spaces of every cardinality relevant to the statement
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Lemma 4.5, p. 20

import Mathlib
import Definitions.hex_f9.hex_8e.Def_EmbSelfTest_POVMAlg

namespace EmbSelfTest

universe u

/-- Lemma 4.5 (arXiv:2609.38083v2, p. 20). Let `A_1`, `A_2` be unital C*-algebras and
`(π, H, v)` a cyclic representation of `A_1 ⊗_max A_2` (presented as `(C, ι₁, ι₂)`). Put
`𝓜_1 = π(A_1 ⊗ 1)`, `𝓜_2 = π(1 ⊗ A_2)` and suppose `𝓜_i = C*(S_i)` for sets `S_i` of
self-adjoint operators. If for every generator `a ∈ S_1` there is `b ∈ 𝓜_2` with `a v = b v`,
and vice versa, then `v` is cyclic and separating for both `𝓜_1` and `𝓜_2`. -/
theorem lemma_4_5 {A₁ A₂ C : Type u} [CStarAlgebra A₁] [CStarAlgebra A₂] [CStarAlgebra C]
    (ι₁ : A₁ →⋆ₐ[ℂ] C) (ι₂ : A₂ →⋆ₐ[ℂ] C) (hC : IsMaxTensor ι₁ ι₂)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : C →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (hcyc : Dense (Set.range fun c => π c v))
    (S₁ S₂ : Set (H →L[ℂ] H)) (hS₁sa : ∀ a ∈ S₁, IsSelfAdjoint a)
    (hS₂sa : ∀ a ∈ S₂, IsSelfAdjoint a)
    (hS₁ : cstar S₁ = (π.comp ι₁).range) (hS₂ : cstar S₂ = (π.comp ι₂).range)
    (h₁₂ : ∀ a ∈ S₁, ∃ b ∈ (π.comp ι₂).range, a v = b v)
    (h₂₁ : ∀ a ∈ S₂, ∃ b ∈ (π.comp ι₁).range, a v = b v) :
    Dense {w : H | ∃ x ∈ (π.comp ι₁).range, w = x v} ∧
    Dense {w : H | ∃ x ∈ (π.comp ι₂).range, w = x v} ∧
    (∀ x ∈ (π.comp ι₁).range, x v = 0 → x = 0) ∧
    (∀ x ∈ (π.comp ι₂).range, x v = 0 → x = 0) := by sorry

end EmbSelfTest
