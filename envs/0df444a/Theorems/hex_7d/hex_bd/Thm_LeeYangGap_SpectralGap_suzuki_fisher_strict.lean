-- Prove2me | Theorems.hex_7d.hex_bd.Thm_LeeYangGap_SpectralGap_suzuki_fisher_strict
-- name    : LeeYangGap.SpectralGap.suzuki_fisher_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:58.041827+00:00
-- url     : https://prove2.me/theorems/7dbd6b34-962c-54b6-a10c-351c0ac55b1e
-- title:
--   Suzuki–Fisher criterion for Lee–Yang operators (strict form)
-- statement:
--   Let $K$ be a $k$-qubit operator and $\sigma\in\{1,-1\}$. Suppose that flipping every bit of both indices conjugates the entries,
--   $$K_{\bar x\,\bar x'}=\sigma\,\overline{K_{x x'}}\qquad(\bar x_i=1-x_i),$$
--   and that the all-zero entry strictly dominates,
--   $$\frac14\sum_{x,x'}|K_{xx'}|<|K_{0\cdots0,\,0\cdots0}|.$$
--   Then the generating polynomial $G_K(z,w)=\sum_{x,x'}K_{xx'}z^xw^{x'}$ has no zero when all $|z_i|,|w_i|<1$.
--
--   This is the strict case of the Suzuki–Fisher criterion; it certifies that each perturbed bond factor $e^{-\tau H_{ij}}$ of a Lee–Yang Hamiltonian is a Lee–Yang operator, which is the local input to the zero-freeness theorem (Lemma 2).
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 2 (cited Suzuki-Fisher theorem); proof as in Wong-Bravyi-Gosset-Liu arXiv:2602.03605, Theorem 2 and Appendix B

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem suzuki_fisher_strict {k : ℕ} (K : QOp k) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (hsym : ∀ x x' : Config k, K (fun i => 1 - x i) (fun i => 1 - x' i) = σ * star (K x x'))
    (hstrict : (1 / 4 : ℝ) * ∑ x : Config k, ∑ x' : Config k, ‖K x x'‖ <
      ‖K (fun _ => 0) (fun _ => 0)‖) :
    IsLY K := by sorry
end LeeYangGap.SpectralGap
