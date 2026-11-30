-- Prove2me | Theorems.hex_5f.hex_f0.Thm_IncoherentPurity_Adaptive_spike_lower
-- name    : IncoherentPurity.Adaptive.spike_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:14:33.52991+00:00
-- url     : https://prove2.me/theorems/5ff056df-727f-5a66-8748-a461feb6a193
-- title:
--   Adaptive incoherent purity estimation needs $\Omega(\sqrt d/\varepsilon^2)$ copies
-- statement:
--   This is the $\sqrt d/\varepsilon^2$ part of the adaptive lower bound in Proposition 6.1 of Lee–Wadhwa.
--
--   There are absolute constants $c,\varepsilon_0>0$ and an integer $d_0>1$ with the following property. Let $d\ge d_0$ and $0<\varepsilon\le\varepsilon_0$. Every adaptive incoherent protocol (classical seed, history-dependent single-copy POVMs on arbitrary measurable outcome spaces, measurable real output) that achieves relative-error purity estimation
--   $$\Pr_\rho\bigl(|\widehat P-\operatorname{tr}\rho^2|\le\varepsilon\operatorname{tr}\rho^2\bigr)\ge\tfrac23\quad\text{for every state }\rho$$
--   with $N$ copies satisfies
--   $$N\ \ge\ c\,\frac{\sqrt d}{\varepsilon^2}.$$
--
--   The source derives this term from the lower bound of Acharya, Issa, Shende and Wagner [AISW20], which holds even for entangled measurements. Together with the mixedness contribution $\Omega(d^{3/2}/\varepsilon)$ (Proposition 5.2), it gives Proposition 6.1.
--
--   **Formalization Note** `Protocol`, `Succeeds` and `powerSum` are the mission's published definitions; the statement concerns incoherent (single-copy, possibly adaptive) protocols only.
-- source:
--   Junseo Lee and Chirag Wadhwa, Optimal Purity Estimation with Incoherent Measurements, STOC 2027 submission #66, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/66.pdf, p.17-18, Proposition 6.1 (eq. 6.1), second term, citing [AISW20] (Acharya, Issa, Shende, Wagner 2020, Estimating quantum entropy)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- The `√d/ε²` term of Proposition 6.1, PDF p.17–18 (source cites [AISW20]); pinned source hash 7d80a6695c9c0b12bfa088a8f47d2a298b93f9fde9668867acfb4a95b19f03ce. -/
theorem spike_lower : ∃ (c ε₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ (N : ℕ) (P : Protocol d), Succeeds P N ε → c * (Real.sqrt d / ε^2) ≤ (N : ℝ) := by sorry

end IncoherentPurity.Adaptive
