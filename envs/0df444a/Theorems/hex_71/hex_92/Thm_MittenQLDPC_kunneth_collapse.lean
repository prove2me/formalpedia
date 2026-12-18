-- Prove2me | Theorems.hex_71.hex_92.Thm_MittenQLDPC_kunneth_collapse
-- name    : MittenQLDPC.kunneth_collapse
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:03.873251+00:00
-- url     : https://prove2.me/theorems/7192ff90-9fd9-5c6f-a18c-856e60d5475f
-- title:
--   Künneth collapse under square invertibility (Appendix B.3) — $H_1(Q)\cong H_1(C^A)\otimes_{\mathcal R}H_0(\widehat C^B)\cong\mathcal R^{f_Af_B}$
-- statement:
--   Let $A$ satisfy the square invertibility condition with respect to $L$ and $B$ with respect to $R$. For the complexes $C^A:\mathcal R^{c_1}\xrightarrow{A}\mathcal R^{r_1}$ and $\widehat C^B:\mathcal R^{r_2}\to\mathcal R^{c_2}$ and $Q=C^A\otimes_{\mathcal R}\widehat C^B$ (whose middle homology is $\ker H_X/\operatorname{rowspace}H_Z$ of $\mathrm{LP}(A,B)$): (a) $H_1(C^A)=\ker A\cong\mathcal R^{f_A}$ (restriction to the free coordinates is bijective), $H_0(C^A)=\operatorname{coker}A=0$, $H_1(\widehat C^B)=0$ and $H_0(\widehat C^B)\cong\mathcal R^{f_B}$ (free-supported vectors represent each class exactly once); (b) the Künneth map $H_1(C^A)\otimes_{\mathcal R}H_0(\widehat C^B)\to H_1(Q)$, $[x]\otimes[z]\mapsto[x\otimes z]$, is an isomorphism: the $\mathbb F_2$-linear map on $\ker A\otimes_{\mathbb F_2}H_0(\widehat C^B)$ with $x\otimes[z]\mapsto[(b(\operatorname{vec}(x\otimes_{\mathcal R}z)),0)]$ exists, is surjective, and its kernel is exactly the span of the balancing relations $(xa)\otimes[z]-x\otimes[az]$; hence $\dim_{\mathbb F_2}H_1(Q)=f_Af_B|G|$.
--
--   Differences from the source:
--   - reading: dual complex Ĉ^B with boundary y ↦ B*y, (B*y)_i = Σ_j y_j (B*)_{ij} (A46)-(A47), "after binary expansion represented by R(B*)" → image of the dual boundary = {y B : y ∈ R^{1×r₂}}, i.e. b(image) = im R(B*) (Proposition 2: R(B*) b(y) = b(y B)), the convention of Definition 10, (B8) and Theorem 4; reason: the coordinate formula (A47) and the claim "represented by R(B*)" differ by the involution on the entries of B; the binary H_Z of Definition 10, whose middle homology the paper identifies with H₁(Q) and with the logical Z classes, requires R(B*); we follow the binary convention
--   - encoding: homology modules H₁(C^A), H₀(Ĉ^B), H₁(Q); tensor product over R (Definition 14); isomorphisms ≅ R^{f} → ker A as an F2-subspace of R^{c₁}; R^{c₂}/{yB}; H₁(Q) = ker H_X / rowspace H_Z (F2); ⊗_R as ker A ⊗_{F2} H₀ modulo the span of the balancing relations; the isomorphisms as explicit free-coordinate bijections and as "∃ κ linear, surjective, ker κ = balancing relations"; reason: Mathlib has no balanced tensor product over a noncommutative ring; Definition 14's group is exactly the F2-tensor product modulo the balancing relation (biadditivity is already imposed, and all groups here have exponent 2)
--   - encoding: after possibly reordering columns, M = [M_free | M_pivot]; free coordinates indexed 1..f → pivot columns given by an embedding p : Fin r ↪ Fin c (any order); free columns indexed by the subtype FreeCol p of non-pivot columns; reason: every reordering is such an embedding; invertibility of the pivot block does not depend on the order of its columns; relabelling of the free index
-- source:
--   arXiv:2607.28795v2, Kunneth collapse under square invertibility (Appendix B.3, PDF 37-38), p. 37

import Mathlib
import Definitions.hex_66.hex_80.Def_MittenQLDPC_KunnethComplex

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes TensorProduct

/-- **Künneth collapse under square invertibility** (arXiv:2607.28795v2, Appendix B.3, pp. 37-38).
Let `A ∈ R^{r₁×c₁}` satisfy the square invertibility condition with respect to `L` (pivots `pA`)
and `B ∈ R^{r₂×c₂}` with respect to `R` (pivots `pB`). Then
(a) `H₁(C^A) = ker A ≅ R^{f_A}` (restriction to the free coordinates is a bijection),
`H₀(C^A) = coker A = 0`, `H₁(dual C^B) = 0` and `H₀(dual C^B) ≅ R^{f_B}` (free-supported vectors
represent every class exactly once);
(b) the Künneth map `H₁(C^A) ⊗_R H₀(dual C^B) → H₁(Q)`, `[x] ⊗ [z] ↦ [x ⊗ z]`, is an isomorphism:
it is induced by an `F₂`-linear map on `ker A ⊗_{F₂} H₀(dual C^B)` sending `x ⊗ [z]` to the class of
`(b(vec(x ⊗_R z)), 0)`, which is surjective and whose kernel is exactly the span of the balancing
relations `(x a) ⊗ [z] − x ⊗ [a z]` (so the induced map on `⊗_R` is bijective); hence
`dim_{F₂} H₁(Q) = f_A f_B |G|`. -/
theorem kunneth_collapse {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    Function.Bijective (fun x : kerA A => fun α : FreeCol pA => (x : Fin c₁ → GA G) α.1) ∧
    (∀ y : Fin r₁ → GA G, ∃ x : Fin c₁ → GA G, A *ᵥ x = y) ∧
    (∀ y : Fin r₂ → GA G, y ᵥ* B = 0 → y = 0) ∧
    Function.Bijective (fun z : FreeCol pB → GA G =>
      (Submodule.Quotient.mk (extendFree pB z) : H0B B)) ∧
    (∃ κ : kerA A ⊗[ZMod 2] H0B B →ₗ[ZMod 2] H1Q A B,
      (∀ (x : kerA A) (z : Fin c₂ → GA G),
        ∃ h : kunnethVec (r₁ := r₁) (r₂ := r₂) (x : Fin c₁ → GA G) z ∈ kerHX A B,
          κ (x ⊗ₜ Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, h⟩) ∧
      LinearMap.range κ = ⊤ ∧ LinearMap.ker κ = balRel A B) ∧
    Module.finrank (ZMod 2) (H1Q A B) = (c₁ - r₁) * (c₂ - r₂) * Fintype.card G := by sorry

end MittenQLDPC
