-- Prove2me | Theorems.hex_87.hex_4e.Thm_TrotterError_lemma_6
-- name    : TrotterError.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:47.599646+00:00
-- url     : https://prove2.me/theorems/874ed33a-1362-5d20-96c6-d7c3978b9863
-- title:
--   Lemma 6 — 1-norm scaling: ‖S(t) − e^{tH}‖ = O((Σ‖H_γ‖t)^{p+1}e^{tΥΣ‖H_γ‖}), and O((Σ‖H_γ‖t)^{p+1}) for anti-Hermitian H_γ
-- statement:
--   For every $p\in\mathbb N$ and $\Upsilon\ge1$ there is $C\ge0$ depending only on $p,\Upsilon$ such that for every dimension, every $\Gamma$, all operators $H_1,\dots,H_\Gamma$ and every $\Upsilon$-stage product formula with $|a_{(\upsilon,\gamma)}|\le1$ that is of order $p$ for these $H_\gamma$, and every $t\ge0$, with $N=\sum_\gamma\|H_\gamma\|$: $\|S(t)-e^{tH}\|\le C(Nt)^{p+1}e^{t\Upsilon N}$ (17), and $\|S(t)-e^{tH}\|\le C(Nt)^{p+1}$ (18) if every $H_\gamma$ is anti-Hermitian.
--
--   Differences from the source:
--   - generalization: S is a pth-order product formula (S(t) = e^{tH} + O(t^{p+1}) for the formula) → only the order condition ‖S(t) − e^{tH}‖ ≤ c|t|^{p+1} near t = 0 for the given summands H_γ (`F.IsOrder p H`); reason: a formula of order p for all summands satisfies it for the given ones; the proof (Section 3.3, Appendices B-C) uses only this order condition
--   - reading: asymptotic O(·) with constants depending on p and Υ only (p. 13) → ∃ C before all other data, depending only on (p, Υ); the bound holds for every t ≥ 0, every dimension, Γ, H_γ, |a_(υ,γ)| ≤ 1 and π_υ; reason: the standing assumption of Section 2.3 (p. 13) says the constants hidden in O may depend only on p and Υ; the conclusion is stated for all t ≥ 0
--   - reading: a product formula with Υ stages → Υ ≥ 1; reason: a product formula has at least one stage; for Υ = 0 (S = I) the bound fails already at p = 0 with H = I (‖I − e^{t}‖ grows like e^{t})
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Lemma 6, p. 13

import Definitions.hex_17.hex_78.Def_TrotterError_ProductFormula

open scoped Matrix.Norms.L2Operator

namespace TrotterError

open ProductFormula

/-- **Lemma 6** (Trotter error with 1-norm scaling), arXiv:1912.08854v3, p. 13. For every order
`p` and number of stages `Υ ≥ 1` there is a constant `C ≥ 0` (depending only on `p` and `Υ`) such
that for every dimension, every `Γ`, all operators `H_1, …, H_Γ`, all coefficients
`|a_(υ,γ)| ≤ 1` and permutations `π_υ` for which `S(t) = ∏_υ ∏_γ e^{t a_(υ,γ) H_{π_υ(γ)}}` is a
`p`th-order product formula, and every `t ≥ 0`, writing `N = Σ_γ ‖H_γ‖`:
`‖S(t) − e^{tH}‖ ≤ C (N t)^{p+1} e^{tΥN}` (17), and `‖S(t) − e^{tH}‖ ≤ C (N t)^{p+1}` (18) when
the `H_γ` are anti-Hermitian. -/
theorem lemma_6 (p Υ : ℕ) (hΥ : 1 ≤ Υ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (H : Fin Γ → Op ι)
        (F : ProductFormula Υ Γ), F.CoeffBounded → F.IsOrder p H → ∀ t : ℝ, 0 ≤ t →
          ‖F.S H t - eT t (Hsum H)‖ ≤
              C * ((∑ γ, ‖H γ‖) * t) ^ (p + 1) * Real.exp (t * Υ * ∑ γ, ‖H γ‖) ∧
            ((∀ γ, IsAntiHermitian (H γ)) →
              ‖F.S H t - eT t (Hsum H)‖ ≤ C * ((∑ γ, ‖H γ‖) * t) ^ (p + 1)) := by sorry

end TrotterError
