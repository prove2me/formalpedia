-- Prove2me | Theorems.hex_da.hex_0c.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_logarithmMeasure
-- name    : OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T17:39:06.906545+00:00
-- url     : https://prove2.me/theorems/da0c1567-c848-515f-8a63-b8c8bd8dd988
-- title:
--   Theorem 3.5 — a lower bound for polynomial values at independent p-adic logarithms
-- statement:
--   OpenAI, p. 19: “**Theorem 3.5** (An estimate for polynomial values). *Fix the embedding $\iota_p : \overline{\mathbf{Q}} \hookrightarrow \mathbf{C}_p$. Let $L$ be a rationally independent tuple of $p$-adic logarithms of nonzero algebraic numbers at this embedding. For every fixed integer $k \ge 2$ there is a constant $C > 0$ such that, for all sufficiently large $H$, every nonzero integer polynomial $A_0$ of total degree at most $k$ with coefficient height at most $H$ satisfies* $-\log_2 |A_0(L)|_p \le 2^{(\log_2 H)^C}$. *Fix also $r_0 \ge 1$. The same estimate holds for all nonzero $A_0$ of degree at most $k$ with coefficients in a common number field of degree at most $r_0$ over $\mathbf{Q}$, each coefficient of absolute multiplicative Weil height at most $H$. We evaluate via $\iota_p$. Both $C$ and the threshold for $H$ may now depend on $r_0$ but are uniform in the field and in $A_0$.*”
--
--   The statement: for every prime $p$, every finite index type `ι` and every family `a : ι → ℂ_[p]` of nonzero elements algebraic over $\mathbb{Q}$ such that `log ∘ a` is linearly independent over $\mathbb{Q}$, and every natural number $k \ge 2$, there are a real $C > 0$ and a real $H_0$ such that for every real $H \ge H_0$ and every nonzero polynomial `A` over $\mathbb{Z}$ in the variables indexed by `ι`, of total degree at most $k$ and with every coefficient of absolute value at most $H$: the value `aeval (log ∘ a) A` in `ℂ_[p]` is nonzero, and $-\log_2$ of its norm is at most $2^{(\log_2 H)^C}$ (the real power `(2 : ℝ) ^ (Real.logb 2 H ^ C)`).
--
--   *Formalization note.* The Lean states only the first estimate of the printed theorem, for polynomials with integer coefficients. The second estimate, for coefficients in a number field of degree at most $r_0$ with a bound on the multiplicative Weil height, is not stated. The “coefficient height” of an integer polynomial is taken to be the largest absolute value of a coefficient. The tuple $L$ is given as the family `log ∘ a` for algebraic `a i ≠ 0`, as in Theorem 1.1, with `ι` finite. That the value is nonzero is stated as a conjunct (the printed inequality holds only if $A_0(L) \neq 0$, since otherwise $-\log_2 |A_0(L)|_p$ is not a real number).
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross–Kuz’min, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf, p. 19, Theorem 3.5 (integer coefficients); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicLogarithms.lean (result family 382), Apache License 2.0

import Definitions.hex_d8.hex_57.Def_PadicLogarithms
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial

attribute [local instance 2000] Valued.completable

theorem logarithmMeasure :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C) := by
  sorry

end OAI.NumberTheory.Transcendence.PadicLogarithms
