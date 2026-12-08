-- Prove2me | Theorems.hex_bb.hex_e6.Thm_TrotterError_theorem_11
-- name    : TrotterError.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:20.836042+00:00
-- url     : https://prove2.me/theorems/bbe6d4ce-a549-5def-aad7-a80365c9d5e8
-- title:
--   Theorem 11 — commutator scaling: ‖A(t)‖, ‖M(t)‖ = O(α̃_comm t^{p+1}e^{2tΥΣ‖H_γ‖}); O(α̃_comm t^{p+1}) for anti-Hermitian H_γ
-- statement:
--   For every $p\in\mathbb N$ and $\Upsilon\ge1$ there is $C\ge0$ depending only on $p,\Upsilon$ such that for every dimension, every $\Gamma$, all operators $H_1,\dots,H_\Gamma$ and every $\Upsilon$-stage product formula $S(t)=\prod_{\upsilon=1}^{\Upsilon}\prod_{\gamma=1}^{\Gamma}e^{ta_{(\upsilon,\gamma)}H_{\pi_\upsilon(\gamma)}}$ with $|a_{(\upsilon,\gamma)}|\le1$ that is of order $p$ for these $H_\gamma$, and every $t\ge0$: with $H=\sum_\gamma H_\gamma$, $\mathscr A(t)=S(t)-e^{tH}$, $\mathscr M(t)=e^{-tH}S(t)-I$ (so $S(t)=e^{tH}(I+\mathscr M(t))$), $\tilde\alpha_{\rm comm}=\sum_{\gamma_1,\dots,\gamma_{p+1}=1}^{\Gamma}\|[H_{\gamma_{p+1}},\cdots[H_{\gamma_2},H_{\gamma_1}]]\|$ and $N=\sum_\gamma\|H_\gamma\|$:
--   $$\|\mathscr A(t)\|\le C\tilde\alpha_{\rm comm}t^{p+1}e^{2t\Upsilon N},\qquad\|\mathscr M(t)\|\le C\tilde\alpha_{\rm comm}t^{p+1}e^{2t\Upsilon N},$$
--   and if every $H_\gamma$ is anti-Hermitian, $\|\mathscr A(t)\|\le C\tilde\alpha_{\rm comm}t^{p+1}$ and $\|\mathscr M(t)\|\le C\tilde\alpha_{\rm comm}t^{p+1}$.
--
--   Differences from the source:
--   - generalization: S is a pth-order product formula (S(t) = e^{tH} + O(t^{p+1}) for the formula) → only the order condition ‖S(t) − e^{tH}‖ ≤ c|t|^{p+1} near t = 0 for the given summands H_γ (`F.IsOrder p H`); reason: a formula of order p for all summands satisfies it for the given ones; the proof (Section 3.3, Appendices B-C) uses only this order condition
--   - reading: asymptotic O(·) with constants depending on p and Υ only (p. 13) → ∃ C before all other data, depending only on (p, Υ); the bound holds for every t ≥ 0, every dimension, Γ, H_γ, |a_(υ,γ)| ≤ 1 and π_υ; reason: the standing assumption of Section 2.3 (p. 13) says the constants hidden in O may depend only on p and Υ; the conclusion is stated for all t ≥ 0
--   - reading: a product formula with Υ stages → Υ ≥ 1; reason: a product formula has at least one stage; for Υ = 0 (S = I) the bound fails already at p = 0 with H = I (‖I − e^{t}‖ grows like e^{t})
--   - encoding: M(t) defined by S(t) = e^{tH}(I + M(t)) → M(t) = e^{−tH}S(t) − I; reason: e^{tH} is invertible with inverse e^{−tH}, so this is the unique such M(t)
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Theorem 11, p. 22

import Definitions.hex_17.hex_78.Def_TrotterError_ProductFormula

open scoped Matrix.Norms.L2Operator

namespace TrotterError

open ProductFormula

/-- **Theorem 11** (Trotter error with commutator scaling), arXiv:1912.08854v3, p. 22. For every
order `p` and number of stages `Υ ≥ 1` there is a constant `C ≥ 0` (depending only on `p` and `Υ`)
such that for every dimension, every `Γ`, all operators `H_1, …, H_Γ`, all coefficients
`|a_(υ,γ)| ≤ 1` and permutations `π_υ` for which `S(t) = ∏_υ ∏_γ e^{t a_(υ,γ) H_{π_υ(γ)}}` is a
`p`th-order product formula, and every `t ≥ 0`: with the additive error `A(t) = S(t) − e^{tH}`, the
multiplicative error `M(t) = e^{−tH} S(t) − I` (so `S(t) = e^{tH}(I + M(t))`),
`α̃_comm = Σ_{γ_1,…,γ_{p+1}=1}^{Γ} ‖[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]‖` and `N = Σ_γ ‖H_γ‖`,
* `‖A(t)‖ ≤ C α̃_comm t^{p+1} e^{2tΥN}` and `‖M(t)‖ ≤ C α̃_comm t^{p+1} e^{2tΥN}` (54);
* if the `H_γ` are anti-Hermitian, `‖A(t)‖ ≤ C α̃_comm t^{p+1}` and
  `‖M(t)‖ ≤ C α̃_comm t^{p+1}` (55). -/
theorem theorem_11 (p Υ : ℕ) (hΥ : 1 ≤ Υ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (H : Fin Γ → Op ι)
        (F : ProductFormula Υ Γ), F.CoeffBounded → F.IsOrder p H → ∀ t : ℝ, 0 ≤ t →
          (‖F.S H t - eT t (Hsum H)‖ ≤
              C * alphaTilde p H * t ^ (p + 1) * Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) ∧
            ‖eT (-t) (Hsum H) * F.S H t - 1‖ ≤
              C * alphaTilde p H * t ^ (p + 1) * Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖)) ∧
          ((∀ γ, IsAntiHermitian (H γ)) →
            ‖F.S H t - eT t (Hsum H)‖ ≤ C * alphaTilde p H * t ^ (p + 1) ∧
              ‖eT (-t) (Hsum H) * F.S H t - 1‖ ≤ C * alphaTilde p H * t ^ (p + 1)) := by sorry

end TrotterError
