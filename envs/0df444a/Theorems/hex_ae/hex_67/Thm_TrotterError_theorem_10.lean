-- Prove2me | Theorems.hex_ae.hex_67.Thm_TrotterError_theorem_10
-- name    : TrotterError.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:47.684273+00:00
-- url     : https://prove2.me/theorems/ae675def-7bb3-553a-960d-ec473c18b703
-- title:
--   Theorem 10 — commutator expansion of e^{τA_s}⋯e^{τA_1}Be^{−τA_1}⋯e^{−τA_s} with remainder (47) and bounds (48)-(49) (corrected: p ≥ 1 in (46))
-- statement:
--   Let $A_1,\dots,A_s,B$ be operators and $p$ a nonnegative integer. If $p\ge1$, there are operators $C_0,\dots,C_{p-1}$ independent of $\tau$ with
--   $$e^{\tau A_s}\cdots e^{\tau A_1}Be^{-\tau A_1}\cdots e^{-\tau A_s}=C_0+C_1\tau+\dots+C_{p-1}\tau^{p-1}+\mathscr C(\tau)\quad(\tau\in\mathbb R),$$
--   $\mathscr C(\tau)$ the explicit remainder (47). For every $p$ (at $p=0$ the remainder is the empty sum $0$): $\|\mathscr C(\tau)\|\le\alpha_{\rm comm}(A_s,\dots,A_1,B)\frac{|\tau|^p}{p!}e^{2|\tau|\sum_k\|A_k\|}$ for all $\tau$; and $\|\mathscr C(\tau)\|\le\alpha_{\rm comm}(A_s,\dots,A_1,B)\frac{|\tau|^p}{p!}$ when every $A_k$ is anti-Hermitian, where $\alpha_{\rm comm}=\sum_{q_1+\dots+q_s=p}\binom{p}{q_1\cdots q_s}\|\mathrm{ad}^{q_s}_{A_s}\cdots\mathrm{ad}^{q_1}_{A_1}(B)\|$.
--
--   Differences from the source:
--   - correction: the expansion (46) for every nonnegative integer p → (46) for p ≥ 1 (the bounds (48)-(49) for every p); reason: boundary convention: for p = 0 the polynomial part C_0 + ⋯ + C_{p−1}τ^{p−1} is empty and (47) is an empty sum (q_k ≠ 0 with q_1 + ⋯ + q_k = 0 is impossible), so (46) would say the conjugation is 0, false for B ≠ 0; (48)-(49) hold at p = 0 (C(τ) = 0) and are kept; Section 3.4 applies the theorem to pth-order formulas, p ≥ 1
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Theorem 10, p. 21

import Definitions.hex_f7.hex_7f.Def_TrotterError_Expansion

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Theorem 10** (Commutator expansion of a conjugation of matrix exponentials),
arXiv:1912.08854v3, p. 21. For operators `A_1, …, A_s, B` and every order `p`: if `p ≥ 1` there
are operators `C_0, …, C_{p−1}` independent of `τ` with
`e^{τA_s} ⋯ e^{τA_1} B e^{−τA_1} ⋯ e^{−τA_s} = C_0 + C_1 τ + ⋯ + C_{p−1} τ^{p−1} + C(τ)` (46) for all
real `τ`, `C(τ)` given by (47) (at `p = 0` the printed (46) fails, see the correction); for every
`p` (at `p = 0`, `C(τ) = 0`)
`‖C(τ)‖ ≤ α_comm(A_s, …, A_1, B) |τ|^p / p! · e^{2|τ| Σ_k ‖A_k‖}` (48) for general operators and
`‖C(τ)‖ ≤ α_comm(A_s, …, A_1, B) |τ|^p / p!` (49) when the `A_k` are anti-Hermitian, where
`α_comm = Σ_{q_1+⋯+q_s=p} (p choose q_1 ⋯ q_s) ‖ad_{A_s}^{q_s} ⋯ ad_{A_1}^{q_1}(B)‖` (50). -/
theorem theorem_10 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (A : Fin s → Op ι) (B : Op ι)
    (p : ℕ) :
    (1 ≤ p → ∃ Cc : Fin p → Op ι, ∀ τ : ℝ,
        conj A B τ = (∑ j : Fin p, ((τ ^ j.val : ℝ) : ℂ) • Cc j) + remC p A B τ) ∧
      (∀ τ : ℝ, ‖remC p A B τ‖ ≤
        alphaComm p A B * |τ| ^ p / (p.factorial : ℝ) * Real.exp (2 * |τ| * ∑ k, ‖A k‖)) ∧
      ((∀ k, IsAntiHermitian (A k)) →
        ∀ τ : ℝ, ‖remC p A B τ‖ ≤ alphaComm p A B * |τ| ^ p / (p.factorial : ℝ)) := by sorry

end TrotterError
