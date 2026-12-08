-- Prove2me | Theorems.hex_6c.hex_d5.Thm_EmbSelfTest_proposition_2_11
-- name    : EmbSelfTest.proposition_2_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:59:43.828163+00:00
-- url     : https://prove2.me/theorems/6cd5d1cc-19af-5350-a3d1-5c46d6988451
-- title:
--   Proposition 2.11 — operator and abstract-state embezzlement protocols are equivalent
-- statement:
--   Let $d\ge2$ and $|\varphi\rangle=\sum_{i<d}\alpha_i\,e_i\otimes e_i\in\mathbb C^d\otimes\mathbb C^d$ with real $\alpha_i$ and $\sum_i\alpha_i^2=1$. Then $\varphi$ admits an exact embezzlement protocol in the operator formulation (Definition 2.9: a Hilbert space $\hat H$, unitaries $V_A$, $V_B$ with $[V_A\otimes1_d,1_d\otimes V_B]=0$ and a catalyst $\Psi$ with $(V_A\otimes1_d)(1_d\otimes V_B)(e_0\otimes\Psi\otimes e_0)=\sum_i\alpha_ie_i\otimes\Psi\otimes e_i$) if and only if it admits one in the abstract-state formulation (Definition 2.10: unital C$^*$-algebras $\mathcal A,\mathcal B$, a state $f$ on $\mathcal A\otimes_{\max}\mathcal B$ and $r\in\mathcal A^d$, $t\in\mathcal B^d$ with $\sum r_i^*r_i\le1$, $\sum t_i^*t_i\le1$, $f(r_i\otimes t_j)=\delta_{ij}\alpha_i$).
--
--   Differences from the source:
--   - generalization: (real) Schmidt decomposition of φ, i.e. Schmidt coefficients α_i ≥ 0 with Σ α_i² = 1 → any real α_i with Σ α_i² = 1; reason: neither direction of the proof (p. 11) uses the sign of α_i; nonnegative α is a special case, so the statement specializes to the source
--   - encoding: vectors and operators on ℂ^d ⊗ Ĥ, Ĥ ⊗ ℂ^d and ℂ^d ⊗ Ĥ ⊗ ℂ^d → families of Ĥ-components (PiLp 2 over Fin d; v a c for the triple product), V_A ⊗ 1_d and 1_d ⊗ V_B acting on the corresponding indices; reason: canonical identifications; no instance changes
--   - encoding: a state on A ⊗max B; Σ r_i^* r_i ≤ 1 → a state on a presentation IsMaxTensor ιA ιB, f(ιA r_i · ιB t_j); 1 − Σ r_i^* r_i = b^* b for some b; reason: Mathlib has no ⊗max; in a C*-algebra x ≥ 0 iff x = b^* b
--   - encoding: e_0 ∈ ℂ^d → index 0 : Fin d via [NeZero d]; reason: implied by d ≥ 2; excludes nothing
--   - encoding: Hilbert spaces of arbitrary dimension → Hilbert spaces (and presentations) in one fixed universe u; the statement is universe-polymorphic; reason: Lean needs a universe for the type of a Hilbert space; every universe contains spaces of every cardinality relevant to the statement
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Proposition 2.11, p. 10

import Mathlib
import Definitions.hex_15.hex_96.Def_EmbSelfTest_Embezzlement
import Definitions.hex_f6.hex_c5.Def_EmbSelfTest_Models

namespace EmbSelfTest

universe u

/-- Proposition 2.11 (arXiv:2609.38083v2, p. 10). Let `d ≥ 2` and
`|φ⟩ = Σ_{i<d} α_i e_i ⊗ e_i ∈ ℂ^d ⊗ ℂ^d` with real `α_i`, `Σ α_i² = 1`. Then `|φ⟩` admits an
exact embezzlement protocol in the operator formulation (Definition 2.9: a Hilbert space `Ĥ`,
commuting unitaries `V_A ⊗ 1_d`, `1_d ⊗ V_B` and a catalyst `Ψ`) if and only if it admits one in
the abstract-state formulation (Definition 2.10: unital C*-algebras `A`, `B`, a state `f` on
`A ⊗_max B`, and `r ∈ A^d`, `t ∈ B^d` with `Σ r_i^* r_i ≤ 1`, `Σ t_i^* t_i ≤ 1`,
`f(r_i ⊗ t_j) = δ_ij α_i`). -/
theorem proposition_2_11 {d : ℕ} [NeZero d] (hd : 2 ≤ d) (α : Fin d → ℝ)
    (hα : ∑ i, α i ^ 2 = 1) :
    (∃ (Hh : HilbSpace.{u})
      (VA VB : PiLp 2 (fun _ : Fin d => Hh) →L[ℂ] PiLp 2 (fun _ : Fin d => Hh)) (Ψ : Hh),
      IsOperatorProtocol α VA VB Ψ) ↔
    (∃ (A' B' C : Type u) (_ : CStarAlgebra A') (_ : CStarAlgebra B') (_ : CStarAlgebra C)
      (ιA : A' →⋆ₐ[ℂ] C) (ιB : B' →⋆ₐ[ℂ] C) (f : C →ₗ[ℂ] ℂ) (r : Fin d → A') (t : Fin d → B'),
      IsAbstractProtocol α ιA ιB f r t) := by sorry

end EmbSelfTest
