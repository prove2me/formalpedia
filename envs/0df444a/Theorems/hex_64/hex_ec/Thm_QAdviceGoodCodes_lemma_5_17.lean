-- Prove2me | Theorems.hex_64.hex_ec.Thm_QAdviceGoodCodes_lemma_5_17
-- name    : QAdviceGoodCodes.lemma_5_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:23.246485+00:00
-- url     : https://prove2.me/theorems/64ec5334-beae-5b21-ab1e-4bfade5d495b
-- title:
--   Lemma 5.17 (p. 16): the bad-error Fourier mass is at most μ(λ) in expectation
-- statement:
--   Let $C\subseteq\Sigma^n=(\mathbb F_q^s)^n$ be $\mathbb F_q$-linear ($s\ge1$), $\mathrm{Dec}_{C^\perp}:\Sigma^n\to\Sigma^n$, $S\subseteq\{0,1\}^n$, $p\in[0,1]$, $\mu:\mathbb N\to\mathbb R$, and suppose $(C,\mathrm{Dec}_{C^\perp})$ is $(p,\mu,S)$-good. Then for all $\lambda\in\mathbb N$ and $b\in S$,
--   $$\mathbb E_{H\leftarrow\mathrm{Bias}_{n,p,\Sigma}}\Big[\sum_{e\in\mathcal B}|\hat W^{H,b}(e)|^2\Big]\le\mu(\lambda).$$
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.09385v2, Lemma 5.17, p. 16

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

namespace QAdviceGoodCodes

open Classical in
/-- **Lemma 5.17** (arXiv:2602.09385v2, p. 16). If `(C, Dec_{C^⊥})` is `(p, μ, S)`-good, then for
all `λ ∈ ℕ` and `b ∈ S`, `E_{H ← Bias_{n,p,Σ}}[∑_{e ∈ ℬ} |Ŵ^{H,b}(e)|²] ≤ μ(λ)`. -/
theorem lemma_5_17 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ} (hs : 1 ≤ s)
    (C : Submodule F (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (S : Set (Fin n → Bool)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : ℕ → ℝ)
    (hgood : IsGood (C : Set (Word (Fin n) s F)) Dec p μ S) :
    ∀ lam : ℕ, ∀ b ∈ S,
      biasExp p (fun H : Fin n → (Fin s → F) → Bool =>
        ∑ e, if e ∈ badSet (C : Set (Word (Fin n) s F)) Dec then ‖fourier (WHb H b) e‖ ^ 2 else 0)
        ≤ μ lam := by sorry

end QAdviceGoodCodes
