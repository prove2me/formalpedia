-- Prove2me | Theorems.hex_70.hex_4a.Thm_QAdviceGoodCodes_claim_5_18
-- name    : QAdviceGoodCodes.claim_5_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:33.64181+00:00
-- url     : https://prove2.me/theorems/704a5215-5368-5b6a-bade-a30df4eb9dae
-- title:
--   Claim 5.18 (p. 16): pointwise bound on E|(B ⋆ W^{H,b})(z)|²
-- statement:
--   Let $C\subseteq\Sigma^n=(\mathbb F_q^s)^n$ be $\mathbb F_q$-linear ($s\ge1$), $\mathrm{Dec}_{C^\perp}:\Sigma^n\to\Sigma^n$, $S\subseteq\{0,1\}^n$, $p\in[0,1]$, $\mu:\mathbb N\to\mathbb R$, and suppose $(C,\mathrm{Dec}_{C^\perp})$ is $(p,\mu,S)$-good. Then for all $\lambda\in\mathbb N$, $b\in S$ and $z\in\Sigma^n$,
--   $$\mathbb E_{H\leftarrow\mathrm{Bias}_{n,p,\Sigma}}\big[|(B\star W^{H,b})(z)|^2\big]\le\mu(\lambda).$$
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.09385v2, Claim 5.18, p. 16

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Claim 5.18** (arXiv:2602.09385v2, p. 16). If `(C, Dec_{C^⊥})` is `(p, μ, S)`-good, then for
all `λ ∈ ℕ`, `b ∈ S` and `z ∈ Σ^n`, `E_{H ← Bias_{n,p,Σ}}[|(B ⋆ W^{H,b})(z)|²] ≤ μ(λ)`. -/
theorem claim_5_18 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ} (hs : 1 ≤ s)
    (C : Submodule F (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (S : Set (Fin n → Bool)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : ℕ → ℝ)
    (hgood : IsGood (C : Set (Word (Fin n) s F)) Dec p μ S) :
    ∀ lam : ℕ, ∀ b ∈ S, ∀ z : Word (Fin n) s F,
      biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ‖conv (Bfun (C : Set (Word (Fin n) s F)) Dec) (WHb H b) z‖ ^ 2) ≤ μ lam := by sorry

end QAdviceGoodCodes
