-- Prove2me | Theorems.hex_89.hex_05.Thm_QAdviceGoodCodes_claim_5_19
-- name    : QAdviceGoodCodes.claim_5_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:23.742098+00:00
-- url     : https://prove2.me/theorems/8905764b-7d69-5956-9937-677ae5656c73
-- title:
--   Claim 5.19 (p. 17): Parseval identity for the bad-error part of the convolution
-- statement:
--   Let $C\subseteq\Sigma^n$ be $\mathbb F_q$-linear ($s\ge1$) and $\mathrm{Dec}_{C^\perp}:\Sigma^n\to\Sigma^n$. For every $H:[n]\times\Sigma\to\{0,1\}$ and $b\in\{0,1\}^n$,
--   $$\sum_{z\in\Sigma^n}\Big|\sum_{u\in C^\perp,\,e\in\mathcal B:\,u+e=z}\hat V(u)\,\hat W^{H,b}(e)\Big|^2=\sum_{z\in\Sigma^n}\big|(V\cdot(B\star W^{H,b}))(z)\big|^2.$$
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.09385v2, Claim 5.19, p. 17

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

namespace QAdviceGoodCodes

open Classical in
/-- **Claim 5.19** (arXiv:2602.09385v2, p. 17). For every function `H : [n] × Σ → {0,1}` and every
`b ∈ {0,1}^n`,
`∑_z |∑_{u ∈ C^⊥, e ∈ ℬ : u + e = z} V̂(u) · Ŵ^{H,b}(e)|² = ∑_z |(V · (B ⋆ W^{H,b}))(z)|²`. -/
theorem claim_5_19 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ} (hs : 1 ≤ s)
    (C : Submodule F (Word (Fin n) s F)) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (H : Fin n → (Fin s → F) → Bool) (b : Fin n → Bool) :
    ∑ z, ‖∑ u, ∑ e, if u ∈ dual (C : Set (Word (Fin n) s F)) ∧
        e ∈ badSet (C : Set (Word (Fin n) s F)) Dec ∧ u + e = z
      then fourier (codeInd (C : Set (Word (Fin n) s F))) u * fourier (WHb H b) e else 0‖ ^ 2 =
    ∑ z, ‖codeInd (C : Set (Word (Fin n) s F)) z *
      conv (Bfun (C : Set (Word (Fin n) s F)) Dec) (WHb H b) z‖ ^ 2 := by sorry

end QAdviceGoodCodes
