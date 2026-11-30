-- Prove2me | Theorems.hex_a0.hex_d0.Thm_QuantumOnePCA369_PauliPCA_lepskii_estimate_loglog
-- name    : QuantumOnePCA369.PauliPCA.lepskii_estimate_loglog
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:48:56.361751+00:00
-- url     : https://prove2.me/theorems/a0d06c21-39b5-5d5c-9a83-e8de18c2d4b0
-- title:
--   Lepskii estimate with $\log\log(\beta^2_{\max}/\beta^2_{\min})$ (remark after Lemma 3.2)
-- statement:
--   This is the strengthened form of Lepskii's estimate (Lemma 3.2) announced in the remark after it: the ratio $\beta^2_{\max}/\beta^2_{\min}$ inside the logarithm can be replaced by its logarithm.
--
--   There is an absolute constant $C>0$ with the following property. Let $d,M\ge1$ and $0<\beta^2_{\min}$ with $8\beta^2_{\min}\le\beta^2_{\max}$. Let $X_0,X_1,\dots$ be i.i.d. random Hermitian $d\times d$ matrices with integrable entries and integrable entries of $X_0^2$, and let $\beta^2$ satisfy $\|\mathbb EX_0^2\|_\infty\le\beta^2$ and $\beta^2_{\min}\le\beta^2\le\beta^2_{\max}$. Let $\hat X$ be the output of Algorithm 1 (Lepskii's method) with block size $M$ and confidence parameter $\delta>0$. Then
--
--   $$\Pr\Big[\|\hat X-\mathbb EX_0\|_\infty>C\sqrt{\frac{\beta^2\log\big(\log_2(\beta^2_{\max}/\beta^2_{\min})\cdot d/\delta\big)}{M}}\Big]\le\delta .$$
--
--   Compared with Lemma 3.2 (`lepskii_estimate`), the factor $\log(\beta^2_{\max}/\beta^2_{\min}\cdot d/\delta)$ improves to $\log(\log_2(\beta^2_{\max}/\beta^2_{\min})\cdot d/\delta)$. This reflects that the union bound in Lepskii's method runs only over the $I+1=O(\log(\beta^2_{\max}/\beta^2_{\min}))$ thresholds.
--
--   **Formalization Note** The algorithm is the platform definition `lepskii` (with a spectral chooser `ch` implementing the matrix clipping), $\|\cdot\|_\infty$ is `opNorm`, and the expectations are entrywise Bochner integrals. The proof gives $C=30$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 3.2 (Lepskii estimate, p. 7) and the remark immediately after it: "such that if $\beta^2_{\max}\ge\beta^2\ge\beta^2_{\min}$, then with probability at least $1-\delta$, $\|\hat X-\mathbb EX_j\|_\infty\lesssim\sqrt{\beta^2\log(\beta^2_{\max}/\beta^2_{\min}\cdot d/\delta)/M}$. We remark that one can actually replace $\beta^2_{\max}/\beta^2_{\min}$ with a logarithm in this quantity, up to constants in the estimate." Algorithm 1 (p. 7) uses $I=\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil$ and thresholds $\sqrt{\beta_i^2\log(4dI/\delta)/M}$.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii

open MeasureTheory ProbabilityTheory

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_estimate_loglog :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 : ℝ),
        1 ≤ d → 1 ≤ M → 0 < βmin2 → 8 * βmin2 ≤ βmax2 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℕ → Ω → Fin d → Fin d → ℂ) (β2 δ : ℝ),
          iIndepFun X P → (∀ j, IdentDistrib (X j) (X 0) P P) → (∀ j, Measurable (X j)) →
          (∀ j ω, (Matrix.of (X j ω)).IsHermitian) →
          (∀ a b, Integrable (fun ω => X 0 ω a b) P) →
          (∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P) →
          opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2 →
          βmin2 ≤ β2 → β2 ≤ βmax2 → 0 < δ →
          P {ω | ¬ opNorm ((lepskii ch d M βmin2 βmax2 δ (fun j => Matrix.of (X j ω))).val -
                Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P)) ≤
              C * Real.sqrt (β2 * Real.log (Real.logb 2 (βmax2 / βmin2) * d / δ) / M)} ≤ ENNReal.ofReal δ := by sorry

end QuantumOnePCA369.PauliPCA
