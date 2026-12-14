-- Prove2me | Theorems.hex_ae.hex_0f.Thm_MittenQLDPC_proposition_2
-- name    : MittenQLDPC.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:18.041159+00:00
-- url     : https://prove2.me/theorems/ae0f33f8-bd96-565c-950e-2809b7e49576
-- title:
--   Proposition 2 — the binary expansion $b$ is a bijection; $L(M)b(u)=b(Mu)$, $R(M)b(v)=b(vM^*)$ and the Kronecker identities (A29)
-- statement:
--   Let $G$ be a finite group, $\mathcal R=\mathbb F_2[G]$, $M\in\mathcal R^{r\times c}$ and $N\in\mathcal R^{r'\times c'}$. The binary expansion $b:\mathcal R^c\to\mathbb F_2^{c|G|}$ is a bijection, and (i) $L(M)b(u)=b(Mu)$ for every column vector $u\in\mathcal R^c$ and $R(M)b(v)=b(vM^*)$ for every row vector $v\in\mathcal R^{1\times c}$ (A28); (ii) $L(M\otimes I_m)b(\operatorname{vec}V)=b(\operatorname{vec}(MV))$ for $V\in\mathcal R^{c\times m}$ and $R(I_m\otimes N)b(\operatorname{vec}W)=b(\operatorname{vec}(WN^*))$ for $W\in\mathcal R^{m\times c'}$ (A29).
--
--   Differences from the source:
--   - encoding: matrices over R = F2[G] of size r×c; Kronecker products over R with the row-major vec of (A27); qubit vectors (b(vec V), b(vec U)) → Matrix (Fin r) (Fin c) (GA G); Matrix.kronecker on product index types (lexicographic = row-major); qubits ((Fin c₁ × Fin c₂) × G) ⊕ ((Fin r₁ × Fin r₂) × G); reason: relabelling of coordinates; the same check matrices entry for entry
-- source:
--   arXiv:2607.28795v2, Proposition 2, p. 26

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Proposition 2** (arXiv:2607.28795v2, p. 26). For `M ∈ R^{r×c}` and `N ∈ R^{r'×c'}` over
`R = F₂[G]`: the binary expansion `b : R^c → F₂^{c|G|}` is a bijection, and
(i) `L(M) b(u) = b(M u)` for every column vector `u ∈ R^c` and `R(M) b(v) = b(v M*)` for every row
vector `v ∈ R^{1×c}` (A28);
(ii) `L(M ⊗ I_m) b(vec V) = b(vec(M V))` for `V ∈ R^{c×m}` and
`R(I_m ⊗ N) b(vec W) = b(vec(W N*))` for `W ∈ R^{m×c'}` (A29). -/
theorem proposition_2 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r c r' c' m : ℕ}
    (M : Matrix (Fin r) (Fin c) (GA G)) (N : Matrix (Fin r') (Fin c') (GA G)) :
    Function.Bijective (bvec : (Fin c → GA G) → Fin c × G → ZMod 2) ∧
    (∀ u : Fin c → GA G, matL M *ᵥ bvec u = bvec (M *ᵥ u)) ∧
    (∀ v : Fin c → GA G, matR M *ᵥ bvec v = bvec (v ᵥ* conjT M)) ∧
    (∀ V : Matrix (Fin c) (Fin m) (GA G),
      matL (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) (GA G))) *ᵥ bvec (vecM V) = bvec (vecM (M * V))) ∧
    (∀ W : Matrix (Fin m) (Fin c') (GA G),
      matR ((1 : Matrix (Fin m) (Fin m) (GA G)) ⊗ₖ N) *ᵥ bvec (vecM W) =
        bvec (vecM (W * conjT N))) := by sorry

end MittenQLDPC
