-- Prove2me | Theorems.hex_86.hex_e4.Thm_QMAQCMASpecForr_claim_7_8
-- name    : QMAQCMASpecForr.claim_7_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:52.936333+00:00
-- url     : https://prove2.me/theorems/86e44c37-df7b-54eb-877b-6cf965362e11
-- title:
--   Claim 7.8 (corrected: ‖A^S_[Δ]‖ → λ_max(A^S_[Δ]); Strong includes y = 0^n) (proof of Lemma 7.3) (p. 35): A^S ≼ M^S ≼ B^S
-- statement:
--   For every multiset $S$, $\kappa\in[0,1]$ and every $\Delta\subseteq\{0,1\}^n$ (including $\Delta=\{0,1\}^n$): $A^S_{[\Delta]}\preceq M^S_{[\Delta]}\preceq B^S_{[\Delta]}$, and $\lambda_{\max}(A^S_{[\Delta]})\le\|M^S_{[\Delta]}\|\le\|B^S_{[\Delta]}\|$. The page prints $\|A^S_{[\Delta]}\|$ for the first quantity.
--
--   Differences from the source:
--   - correction: in particular ||A^S_[Delta]|| <= ||M^S_[Delta]|| → lambda_max(A^S_[Delta]) <= ||M^S_[Delta]||; reason: the operator-norm form is false: for Delta = {0,1}^n, kappa = 1, l = 10, A^S has the eigenvalue 1/2 + kappa l/2 - kappa^2 l^2/4 = -19.5 at y = 0^n while ||M^S|| <= 1; the proof bounds maximal eigenvalues (p. 35) and M^S >= 0, so lambda_max(M^S) = ||M^S||
--   - reading: M^S_[Delta] for Delta ⊆ {0,1}^n → principal submatrix of H E_U[Pi_U] H; reason: 'including Delta = {0,1}^n' requires the full matrix; for Delta ⊆ S it is E_U[M^{S,U}] restricted
--   - reading: Claim 7.8 inside the proof of Lemma 7.3 → the lemma's kappa in [0,1] as a hypothesis; reason: (35) needs kappa >= 0
--   - correction: Definition 7.2(b): each y in {0,1}^n \ {0^n} is added to U with probability 1 - (1/2)e^{-kappa gamma_y} → every y including 0^n (probability 1 - (1/2)e^{-kappa l} at y = 0^n); reason: evidence: the remark after Definition 7.2 (p. 32) gives 0^n the probability 1 - e^{kappa l}/2 (sign typo); the proof of Claim 7.8 uses E_U[Pi_U] = Diag(1 - (1/2)e^{-kappa gamma_y}) over all y (p. 35); the purification (86) ranges over all y (p. 52). Under the literal (b), Claim 7.8 fails at kappa = 0 (A^S = id/2 > M^S = id/2 - |+^n><+^n|/2) and Lemma 11.2 fails for a query at 0^n
--   - encoding: multiset S = {s_1,...,s_l} and probabilities over Strong → l-tuple s (distinct elements elems s) and finite sums of the explicit probability weights; reason: Definition 7.2(a) samples the s_i independently; Section 5.3 applies set operations to distinct elements
-- source:
--   arXiv:2511.09551v2, Claim 7.8 (proof of Lemma 7.3), p. 35

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 7.8 (corrected: `‖A^S_[Δ]‖` → `λ_max(A^S_[Δ])`)** (proof of Lemma 7.3;
arXiv:2511.09551v2, p. 35). For every `S` and every `Δ ⊆ {0,1}^n` (including `Δ = {0,1}^n`),
`A^S_[Δ] ≼ M^S_[Δ] ≼ B^S_[Δ]`, and `λ_max(A^S_[Δ]) ≤ ‖M^S_[Δ]‖ ≤ ‖B^S_[Δ]‖`. -/
theorem claim_7_8 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (s : Fin ℓ → Cube n) (Δ : Finset (Cube n)) :
    (principal (MSfull κ s) Δ - principal (AS κ s) Δ).PosSemidef ∧
      (principal (BS κ s) Δ - principal (MSfull κ s) Δ).PosSemidef ∧
      lamMax (principal (AS κ s) Δ) ≤ opNorm (principal (MSfull κ s) Δ) ∧
      opNorm (principal (MSfull κ s) Δ) ≤ opNorm (principal (BS κ s) Δ) := by sorry

end QMAQCMASpecForr
