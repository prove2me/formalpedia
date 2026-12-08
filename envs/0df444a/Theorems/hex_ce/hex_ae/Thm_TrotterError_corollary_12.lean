-- Prove2me | Theorems.hex_ce.hex_ae.Thm_TrotterError_corollary_12
-- name    : TrotterError.corollary_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:03.200846+00:00
-- url     : https://prove2.me/theorems/ceae457e-41b4-5ab9-b543-20d4a33ce474
-- title:
--   Corollary 12 — Trotter number with commutator scaling: r = O(α̃_comm^{1/p}t^{1+1/p}/ε^{1/p}) gives ‖S^r(t/r) − e^{tH}‖ ≤ ε
-- statement:
--   For every $p\ge1$ and $\Upsilon\ge1$ there is $C>0$ depending only on $p,\Upsilon$ such that for all anti-Hermitian $H_1,\dots,H_\Gamma$, every $\Upsilon$-stage product formula $S$ with $|a|\le1$ of order $p$ for them, every $t\ge0$, $\varepsilon>0$ and every integer $r\ge1$ with $r\ge C\tilde\alpha_{\rm comm}^{1/p}t^{1+1/p}/\varepsilon^{1/p}$: $\|S(t/r)^r-e^{tH}\|\le\varepsilon$, where $\tilde\alpha_{\rm comm}=\sum_{\gamma_1,\dots,\gamma_{p+1}}\|[H_{\gamma_{p+1}},\cdots[H_{\gamma_2},H_{\gamma_1}]]\|$.
--
--   Differences from the source:
--   - reading: ‖S^r(t/r) − e^{tH}‖ = O(ε) provided r = O(α̃_comm^{1/p}t^{1+1/p}/ε^{1/p}) → ∃ C > 0 (depending on p, Υ): every integer r ≥ max(1, C α̃_comm^{1/p}t^{1+1/p}/ε^{1/p}) gives error ≤ ε; reason: same reading as Corollary 7: the two constants combine by rescaling ε
--   - encoding: 1/p in the exponents → p ≥ 1; reason: the statement is undefined at p = 0; this only excludes the undefined case
--   - generalization: S is a pth-order product formula (S(t) = e^{tH} + O(t^{p+1}) for the formula) → only the order condition ‖S(t) − e^{tH}‖ ≤ c|t|^{p+1} near t = 0 for the given summands H_γ (`F.IsOrder p H`); reason: a formula of order p for all summands satisfies it for the given ones; the proof (Section 3.3, Appendices B-C) uses only this order condition
--   - reading: a product formula with Υ stages → Υ ≥ 1; reason: a product formula has at least one stage; for Υ = 0 (S = I) the bound fails already at p = 0 with H = I (‖I − e^{t}‖ grows like e^{t})
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Corollary 12, p. 22

import Definitions.hex_17.hex_78.Def_TrotterError_ProductFormula

open scoped Matrix.Norms.L2Operator

namespace TrotterError

open ProductFormula

/-- **Corollary 12** (Trotter number with commutator scaling), arXiv:1912.08854v3, p. 22. For every
order `p ≥ 1` and number of stages `Υ ≥ 1` there is a constant `C > 0` (depending only on `p`, `Υ`)
such that for all anti-Hermitian `H_1, …, H_Γ`, every `p`th-order product formula `S` with
`|a_(υ,γ)| ≤ 1`, every `t ≥ 0`, `ε > 0` and every integer
`r ≥ C α̃_comm^{1/p} t^{1+1/p} / ε^{1/p}`, `r ≥ 1`: `‖S(t/r)^r − e^{tH}‖ ≤ ε` (56), where
`α̃_comm = Σ_{γ_1,…,γ_{p+1}} ‖[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]‖`. -/
theorem corollary_12 (p Υ : ℕ) (hp : 1 ≤ p) (hΥ : 1 ≤ Υ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (H : Fin Γ → Op ι)
        (F : ProductFormula Υ Γ), F.CoeffBounded → F.IsOrder p H →
          (∀ γ, IsAntiHermitian (H γ)) → ∀ t ε : ℝ, 0 ≤ t → 0 < ε → ∀ r : ℕ, 1 ≤ r →
            C * alphaTilde p H ^ (1 / (p : ℝ)) * t ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ)) ≤ (r : ℝ) →
              ‖F.S H (t / r) ^ r - eT t (Hsum H)‖ ≤ ε := by sorry

end TrotterError
