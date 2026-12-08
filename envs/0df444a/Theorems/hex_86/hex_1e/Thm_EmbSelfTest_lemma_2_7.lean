-- Prove2me | Theorems.hex_86.hex_1e.Thm_EmbSelfTest_lemma_2_7
-- name    : EmbSelfTest.lemma_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:30.487294+00:00
-- url     : https://prove2.me/theorems/861e33c7-da87-5fa7-8fee-1f953cddac92
-- title:
--   Lemma 2.7 — from PVM to POVM self-tests for locally cyclic states
-- statement:
--   Let $p\in C_{qc}(X,Y,A,B)$. Suppose there is a unique state $f$ on $\mathcal A^{(X,A)}_{PVM}\otimes_{\max}\mathcal A^{(Y,B)}_{PVM}$ realizing $p$ ($f(p^x_a\otimes q^y_b)=p(a,b\mid x,y)$), and $f$ is locally cyclic: in its GNS triple $(\pi_f,H_f,\Omega_f)$, $\overline{\pi_f(\mathcal A_{PVM}\otimes1)\Omega_f}=\overline{\pi_f(1\otimes\mathcal A_{PVM})\Omega_f}=H_f$. Then
--   (a) every cyclic commuting POVM model realizing $p$ is a PVM model, and
--   (b) the unique state on $\mathcal A^{(X,A)}_{POVM}\otimes_{\max}\mathcal A^{(Y,B)}_{POVM}$ realizing $p$ is $f\circ q$, where $q$ is the quotient map $m^x_a\mapsto p^x_a$, $n^y_b\mapsto q^y_b$ ($f\circ q$ is a state realizing $p$, and every state realizing $p$ equals it).
--
--   Differences from the source:
--   - reading: 'f is locally cyclic' with GNS representation (π_f, H_f, Ω_f) → some GNS triple (π, H, Ω) of f has closure(C*(π(p^x_a))Ω) = closure(C*(π(q^y_b))Ω) = H; reason: GNS triples of f are unitarily equivalent, so "some" and "the" agree; π_f(A_PVM ⊗ 1) = C*(π_f(p^x_a ⊗ 1)) because the image of a C*-algebra under a *-homomorphism is closed
--   - encoding: the quotient map q : A_POVM ⊗max A_POVM ↠ A_PVM ⊗max A_PVM → any unital *-homomorphism q with q(m^x_a) = p^x_a, q(n^y_b) = q^y_b; reason: by the universal property there is exactly one such map
--   - encoding: A_PVM ⊗max A_PVM and A_POVM ⊗max A_POVM → presentations IsPVMMaxTensor / IsPOVMMaxTensor; reason: Mathlib has no universal C*-algebras or maximal tensor products; any two presentations are canonically isomorphic, so no instance changes
--   - encoding: Hilbert spaces of arbitrary dimension → Hilbert spaces (and presentations) in one fixed universe u; the statement is universe-polymorphic; reason: Lean needs a universe for the type of a Hilbert space; every universe contains spaces of every cardinality relevant to the statement
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Lemma 2.7, p. 8

import Mathlib
import Definitions.hex_f9.hex_8e.Def_EmbSelfTest_POVMAlg

namespace EmbSelfTest

universe u

/-- Lemma 2.7 (arXiv:2609.38083v2, p. 8). Let `p ∈ C_qc(X, Y, A, B)`. Suppose there is a unique
state `f` on `A_PVM^(X,A) ⊗_max A_PVM^(Y,B)` (presented as `(Cp, pm, pn)`) realizing `p`, and
`f` is locally cyclic: in its GNS triple `(π_f, H_f, Ω_f)`,
`closure(π_f(A_PVM ⊗ 1) Ω_f) = closure(π_f(1 ⊗ A_PVM) Ω_f) = H_f`. Then (a) every cyclic
commuting POVM model realizing `p` is a PVM model, and (b) the unique state on
`A_POVM^(X,A) ⊗_max A_POVM^(Y,B)` realizing `p` is `f ∘ q`, where `q` is the quotient map
`m^x_a ↦ p^x_a`, `n^y_b ↦ q^y_b`. -/
theorem lemma_2_7 {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (p : Correlation X Y A B) (hp : p ∈ Cqc.{u} X Y A B)
    (Cp : Type u) [CStarAlgebra Cp] (pm : X → A → Cp) (pn : Y → B → Cp)
    (hCp : IsPVMMaxTensor Cp pm pn) (f : Cp →ₗ[ℂ] ℂ) (hf : ExactEmbezzlement.IsState f)
    (hfp : ∀ x y a b, f (pm x a * pn y b) = (p a b x y : ℂ))
    (huniq : ∀ g : Cp →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState g →
      (∀ x y a b, g (pm x a * pn y b) = (p a b x y : ℂ)) → g = f)
    (hloc : ∃ (H : HilbSpace.{u}) (π : Cp →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), IsGNS f π Ω ∧
      Dense {v : H | ∃ T ∈ cstar (Set.range fun xa : X × A => π (pm xa.1 xa.2)), v = T Ω} ∧
      Dense {v : H | ∃ T ∈ cstar (Set.range fun yb : Y × B => π (pn yb.1 yb.2)), v = T Ω}) :
    (∀ S : COModel.{u} X Y A B, S.IsCyclic → S.corr = p → S.IsPVM) ∧
    (∀ (C : Type u) [CStarAlgebra C] (m : X → A → C) (n : Y → B → C),
      IsPOVMMaxTensor C m n → ∀ q : C →⋆ₐ[ℂ] Cp, (∀ x a, q (m x a) = pm x a) →
        (∀ y b, q (n y b) = pn y b) →
        ExactEmbezzlement.IsState (f.comp q.toAlgHom.toLinearMap) ∧
        (∀ x y a b, f (q (m x a * n y b)) = (p a b x y : ℂ)) ∧
        ∀ g : C →ₗ[ℂ] ℂ, ExactEmbezzlement.IsState g →
          (∀ x y a b, g (m x a * n y b) = (p a b x y : ℂ)) →
          g = f.comp q.toAlgHom.toLinearMap) := by sorry

end EmbSelfTest
