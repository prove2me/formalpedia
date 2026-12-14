-- Prove2me | Theorems.hex_82.hex_13.Thm_DepthOneCSS_eq_21
-- name    : DepthOneCSS.eq_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:26.314438+00:00
-- url     : https://prove2.me/theorems/82132ebb-98ac-5f91-94ba-deb74ae2ebf7
-- title:
--   Eq. (21) — kernel Z stabilizers commuting with every rotation generator keep the $\sqrt X$ layer's logical action
-- statement:
--   Let $S$ be a positive CSS code, $K$ a kernel without logical qubits, $M$, $N$ arbitrary, and $\prod_j\sqrt X(L'_j)$ a layer that implements a seed logical gate $U$ when the kernel is replaced by $|+\rangle^{\otimes r}$ with the same $M$, $N$. If $[WZ(y)W^\dagger,X(L'_j)]=0$ for all $j$ and all $y\in K_Z$, then the layer preserves $Q$ and keeps its logical action: $W(\psi\otimes\chi)\mapsto W(U\psi\otimes\chi)$. The condition is equivalent to $K_Z\subseteq\ker[\Lambda_K+(\Lambda_S+\Lambda_KM^T)N^T]$, $\Lambda=(\Lambda_S\ \Lambda_K)$ the incidence matrix of the gate supports, and at $N=0$ to $K_Z\subseteq\ker\Lambda_K$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: W = U_M V_N, products of CNOTs → basis permutations (s,u) ↦ (s + Mu, u) and (s,u) ↦ (s, u + Ns), W = U_M V_N with V_N applied first; reason: each circuit is a product of commuting CNOTs, whose product acts exactly so on basis states
--   - reading: 'a layer that implements a logical gate when the kernel is replaced by |+⟩^{⊗r}, with the same M and N' → hypothesis: a seed operator U preserving the seed code space with layer·W(ψ ⊗ |+⟩^r) = W(Uψ ⊗ |+⟩^r) for every seed code vector ψ; reason: the logical action of the all-plus code is a seed logical gate (Lemma 1)
-- source:
--   arXiv:2610.06730v1, Eq. (21) (Section IV D, PDF 8), p. 8

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eq. (21) (Sec. IV D, p. 8; Appendix A 6, p. 18). Let the kernel have no logical qubits, and let
the layer `∏_j √X(L'_j)` implement a logical gate `U` of the seed when the kernel is replaced by
`|+⟩^{⊗r}` with the same `M` and `N`. If every kernel Z stabilizer carried through the coupling
commutes with every rotation generator, `[W Z(y) W†, X(L'_j)] = 0` for all `j` and `y ∈ K_Z`, then
the layer preserves `Q` and keeps its logical action. The condition is equivalent to
`K_Z ⊆ ker[Λ_K + (Λ_S + Λ_K Mᵀ) Nᵀ]` (`K_Z ⊆ ker Λ_K` at `N = 0`), `Λ = (Λ_S Λ_K)` the incidence
matrix of the gate supports. -/
theorem eq_21 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) {n : ℕ} (L : Fin n → Finset (σ ⊕ κ))
    (U : Op σ) (hU : PreservesCode S U)
    (hplus : ∀ ψ ∈ codeSpace S,
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
        opW M N *ᵥ tensorVec (U *ᵥ ψ) plusState) :
    ((∀ y ∈ K.SZ, ∀ j,
        (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
          pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) →
      (∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) ∧
      ∀ ψ ∈ codeSpace S, ∀ χ ∈ codeSpace K,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ χ) =
          opW M N *ᵥ tensorVec (U *ᵥ ψ) χ) ∧
    ((∀ y ∈ K.SZ, ∀ j,
        (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
          pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) ↔
      ∀ y ∈ K.SZ,
        ((Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) +
          ((Matrix.of fun j i => ind (L j) (Sum.inl i) : Matrix (Fin n) σ (ZMod 2)) +
            (Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) * Mᵀ) * Nᵀ)
          *ᵥ y = 0) ∧
    (N = 0 →
      ((∀ y ∈ K.SZ, ∀ j,
          (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
            pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) ↔
        ∀ y ∈ K.SZ, (Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) *ᵥ y = 0)) := by sorry

end DepthOneCSS
