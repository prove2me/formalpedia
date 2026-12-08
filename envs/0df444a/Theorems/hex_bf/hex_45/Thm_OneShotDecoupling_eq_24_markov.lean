-- Prove2me | Theorems.hex_bf.hex_45.Thm_OneShotDecoupling_eq_24_markov
-- name    : OneShotDecoupling.eq_24_markov
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:02.37688+00:00
-- url     : https://prove2.me/theorems/bf4557ad-cf03-50e1-a9a6-4d03f63bf70a
-- title:
--   Eq. (24) — decoupling for most unitaries (Markov bound)
-- statement:
--   Under the premises of Theorem 3.1 ($\varepsilon>0$, $\rho_{AE}\in\mathcal S_=$, $\mathcal T$ a CPM with $\operatorname{Tr}J(\mathcal T)\le1$), for any $\mu>0$,
--   $$\big\|\mathcal T_{A\to B}(U_A\rho_{AE}U_A^\dagger)-\tau_B\otimes\rho_E\big\|_1\le\frac1\mu\,2^{-\frac12H^\varepsilon_{\min}(A|E)_\rho-\frac12H^\varepsilon_{\min}(A|B)_\tau}+\frac{12\varepsilon}\mu$$
--   holds with probability at least $1-\mu$ for $U$ chosen according to the Haar measure.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: real inequality with right side 2^{x} (x possibly −∞) → both sides in [0, ∞]: ENNReal.ofReal of the left side, LeftoverQKD.twoPow (2^{−∞} = 0) on the right; reason: the left side is a finite nonnegative real and the exponent is never +∞ on a normalized ρ, so the comparison is the printed one
--   - reading: (24) is displayed in the text after Theorem 3.1 without its own hypotheses → the premises of Theorem 3.1 plus μ > 0; reason: the sentence introducing (24) derives it from Theorem 3.1 by Markov's inequality
--   - encoding: "holds with probability at least 1 − μ (for U chosen according to the Haar measure)" → haarU A {U | bound} ≥ ENNReal.ofReal (1 − μ); reason: the Haar measure is a probability measure; same statement
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Eq. (24) (Markov bound, Section 3.1, p. 9), p. 9

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Eq. (24)** (Markov bound, Section 3.1, p. 9). Under the premises of Theorem 3.1, for any
`μ > 0`, `‖T_{A→B}(U_A ρ_AE U_A†) − τ_B ⊗ ρ_E‖₁ ≤ (1/μ)·2^{−½H^ε_min(A|E)_ρ − ½H^ε_min(A|B)_τ} + 12ε/μ`
holds with probability at least `1 − μ` for `U` chosen according to the Haar measure. -/
theorem eq_24_markov {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E]
    (ε : ℝ) (hε : 0 < ε) (ρ : Matrix (A × E) (A × E) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hT : IsCPM T) (hτ : (choi T).trace.re ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) :
    ENNReal.ofReal (1 - μ) ≤ (QAdvFew.PoQOracle.Supplement.haarU A)
      {U | ENNReal.ofReal (WildeQIT.traceNorm (applyFirst T (conjFirst (U : Matrix A A ℂ) ρ) -
        QFairEx.ptraceLeft (choi T) ⊗ₖ QFairEx.ptraceLeft ρ)) ≤
        ENNReal.ofReal (1 / μ) * LeftoverQKD.twoPow (-(((1 / 2 : ℝ) : EReal) * LeftoverQKD.smoothHmin ε ρ) -
        ((1 / 2 : ℝ) : EReal) * LeftoverQKD.smoothHmin ε (choi T)) + ENNReal.ofReal (12 * ε / μ)} := by sorry

end OneShotDecoupling
