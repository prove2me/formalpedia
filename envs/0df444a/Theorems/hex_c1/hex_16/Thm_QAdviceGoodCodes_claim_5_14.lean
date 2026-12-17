-- Prove2me | Theorems.hex_c1.hex_16.Thm_QAdviceGoodCodes_claim_5_14
-- name    : QAdviceGoodCodes.claim_5_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:17.900485+00:00
-- url     : https://prove2.me/theorems/c116b676-216f-563e-8295-6a27c872e39e
-- title:
--   Claim 5.14 (p. 15): expected Fourier weights of a biased preimage state
-- statement:
--   Let $p\in[0,1]$, $\Sigma=\mathbb F_q^s$ and $b\in\{0,1\}^n$. For all $i\in[n]$ and $\sigma,\sigma'\in\Sigma\setminus\{0\}$,
--   $$\mathbb E_{H_i\leftarrow\mathrm{Bias}_{p,\Sigma}}\big[|\hat W_i^{H_i,b_i}(0)|^2\big]=\begin{cases}p&b_i=1\\1-p&b_i=0\end{cases}\quad\text{and}\quad\mathbb E_{H_i}\big[|\hat W_i^{H_i,b_i}(\sigma)|^2\big]=\mathbb E_{H_i}\big[|\hat W_i^{H_i,b_i}(\sigma')|^2\big].$$
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.09385v2, Claim 5.14, p. 15

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Claim 5.14** (arXiv:2602.09385v2, p. 15). Fix `b ∈ {0,1}^n`. For all `i ∈ [n]` and
`σ, σ′ ∈ Σ ∖ {0}`, `Σ = F_q^s`:
`E_{H_i ← Bias_{p,Σ}}[|Ŵ_i^{H_i,b_i}(0)|²] = p` if `b_i = 1` and `1 − p` if `b_i = 0`, and
`E_{H_i ← Bias_{p,Σ}}[|Ŵ_i^{H_i,b_i}(σ)|²] = E_{H_i ← Bias_{p,Σ}}[|Ŵ_i^{H_i,b_i}(σ′)|²]`. -/
theorem claim_5_14 {F : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) 0‖ ^ 2) =
        (if b i then p else 1 - p) ∧
      ∀ σ σ' : Fin s → F, σ ≠ 0 → σ' ≠ 0 →
        biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) σ‖ ^ 2) =
          biasExp1 p (fun Hi : (Fin s → F) → Bool => ‖fourierSym (Wi Hi (b i)) σ'‖ ^ 2) := by sorry

end QAdviceGoodCodes
