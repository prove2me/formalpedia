-- Prove2me | Theorems.hex_be.hex_a9.Thm_DepthOneCSS_lemma_1
-- name    : DepthOneCSS.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:02.93457+00:00
-- url     : https://prove2.me/theorems/bea928ca-0523-5c45-9f59-0b2034cd923f
-- title:
--   Lemma 1 — X-diagonal seed gates transfer through copies for the all-plus kernel
-- statement:
--   Let the kernel be all-plus, $K=|+\rangle^{\otimes r}$, with any $M$ and $N$, and $S$ a positive CSS code. If $D_X$ is a logical gate of the seed diagonal in the X basis with phase $e^{i\varphi(z)}$ on the X-basis string $z$, and $c(i)\in F_i$ lies in no other set for each seed qubit $i$, then the operator diagonal in the X basis with phase $e^{i\varphi(x_{c(1)},\dots,x_{c(m)})}$ preserves $Q$ and acts as $D_X$: it maps $W(\psi\otimes|+\rangle^{\otimes r})$ to $W(D_X\psi\otimes|+\rangle^{\otimes r})$ for every seed code vector $\psi$. In particular, if $D_X=\prod_j\sqrt X(L_j)$ is a logical gate, $\prod_j\sqrt X(L'_j)$ implements the same logical gate, where $L'_j$ replaces each $i\in L_j$ by any qubit of $F_i$ in no other set, chosen independently for each $j$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: W = U_M V_N, products of CNOTs → basis permutations (s,u) ↦ (s + Mu, u) and (s,u) ↦ (s, u + Ns), W = U_M V_N with V_N applied first; reason: each circuit is a product of commuting CNOTs, whose product acts exactly so on basis states
--   - encoding: a gate diagonal in the X basis with phase e^{iφ(z)} → xDiagPhase φ = H^{⊗n} diag(e^{iφ}) H^{⊗n}; reason: definition of the X basis
--   - reading: 'preserves Q and acts on it as D_X does on the seed' → maps W(S ⊗ |+⟩^r) into itself and W(ψ ⊗ |+⟩^r) ↦ W(D_X ψ ⊗ |+⟩^r); reason: Q is spanned by these states
-- source:
--   arXiv:2610.06730v1, Lemma 1, p. 17

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Lemma 1 (Transfer of X-diagonal seed gates; Appendix A 5, p. 17). Let the kernel be all-plus,
`K = |+⟩^{⊗r}`, with any `M` and `N`. Let `D_X` be a logical gate of the seed diagonal in the X
basis, with phase `e^{iφ(z)}` on the X-basis string `z`. For each seed qubit `i` choose a qubit
`c(i) ∈ F_i` lying in no other set. Then the operator diagonal in the X basis with phase
`e^{iφ(x_{c(1)}, …, x_{c(m)})}` on the physical X-basis string `x` preserves `Q` and acts on it as `D_X`
does on the seed. In particular, if `D_X = ∏_j √X(L_j)`, the same logical gate is implemented by
`∏_j √X(L'_j)`, where `L'_j` replaces each `i ∈ L_j` by any qubit of `F_i` in no other set, chosen
independently for each `j`. -/
theorem lemma_1 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (hS : S.IsValid) (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (∀ (φ : BVec σ → ℝ) (c : σ → σ ⊕ κ), PreservesCode S (xDiagPhase φ) →
      (∀ i, c i ∈ privateQubits M i) →
      (∀ ψ ∈ coupledSpace S (allPlus κ) M N,
        xDiagPhase (fun x => φ (fun i => x (c i))) *ᵥ ψ ∈ coupledSpace S (allPlus κ) M N) ∧
      ∀ ψ ∈ codeSpace S,
        xDiagPhase (fun x => φ (fun i => x (c i))) *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
          opW M N *ᵥ tensorVec (xDiagPhase φ *ᵥ ψ) plusState) ∧
    (∀ (n : ℕ) (L : Fin n → Finset σ) (c : Fin n → σ → σ ⊕ κ),
      PreservesCode S (List.ofFn fun j => sqrtXParity (L j)).prod →
      (∀ j, ∀ i ∈ L j, c j i ∈ privateQubits M i) →
      (∀ ψ ∈ coupledSpace S (allPlus κ) M N,
        (List.ofFn fun j => sqrtXParity ((L j).image (c j))).prod *ᵥ ψ ∈
          coupledSpace S (allPlus κ) M N) ∧
      ∀ ψ ∈ codeSpace S,
        (List.ofFn fun j => sqrtXParity ((L j).image (c j))).prod *ᵥ
            (opW M N *ᵥ tensorVec ψ plusState) =
          opW M N *ᵥ tensorVec ((List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ) plusState) := by sorry

end DepthOneCSS
