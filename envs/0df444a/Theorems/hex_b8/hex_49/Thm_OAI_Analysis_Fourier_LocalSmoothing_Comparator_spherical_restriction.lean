-- Prove2me | Theorems.hex_b8.hex_49.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_spherical_restriction
-- name    : OAI.Analysis.Fourier.LocalSmoothing.Comparator.spherical_restriction
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T08:36:35.969322+00:00
-- url     : https://prove2.me/theorems/b849f4b6-b5f7-54cc-bfce-6ae757e2b1e2
-- title:
--   Corollary 9.3 — global Fourier extension from the sphere
-- statement:
--   OpenAI, pp. 28–29: “**Corollary 9.3** (Global Fourier extension). Let $1 < a \leq \infty$ and $b < \infty$. If $b > p_{\mathrm c}$, $b > \frac{n+1}{n-1} a'$, then $\|Eg\|_{L^b(\mathbb R^n)} \lesssim_{n,a,b} \|g\|_{L^a(S^{n-1})}$, $\|E_\Sigma G\|_{L^b(\mathbb R^{n+1})} \lesssim_{n,a,b} \|G\|_{L^a(\Sigma)}$. These are strong estimates, including when $a = \infty$. For $b = \infty$ both estimates hold for every $1 \leq a \leq \infty$.” Here $p_{\mathrm c} = 2n/(n-1)$, $1/a + 1/a' = 1$, and, p. 27: “For $g$ on $S^{n-1}$ write $Eg(X) = \int_{S^{n-1}} e^{\mathrm iX\cdot\omega} g(\omega)\,\mathrm d\sigma(\omega)$.”
--
--   The statement: for every integer $n \geq 2$, every $a \in (1, \infty]$ and every real $b$ with $b > 2n/(n-1)$ and $b > \frac{n+1}{n-1} a'$ (where $a' = a/(a-1)$, and $a' = 1$ for $a = \infty$), there is $C > 0$ such that every complex-valued $g \in L^a(\sigma)$ has extension $Eg$ (`sphericalExtension g`) in $L^b(\mathbb R^n)$ with
--   $$\|Eg\|_{L^b(\mathbb R^n)} \leq C\,\|g\|_{L^a(\sigma)},$$
--   where $\sigma$ is the surface measure of $S^{n-1}$.
--
--   *Formalization note.* Only the sphere estimate with $b < \infty$ (the first of the two displayed estimates) is stated. The estimate for the truncated cone $\Sigma$, at every $a$ including $a = \infty$, and the claim for $b = \infty$ (both estimates, every $1 \leq a \leq \infty$) are not part of this statement. The statement also does not assert that the integral defining $Eg(x)$ converges; by Mathlib's convention it would be $0$ for a non-integrable integrand.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release preprint, October 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf, p. 28–29, Corollary 9.3; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LocalSmoothing.lean (result family 079), Apache License 2.0

import Definitions.hex_3c.hex_9b.Def_EuclideanLocalSmoothing

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications

namespace OAI.Analysis.Fourier.LocalSmoothing.Comparator

theorem spherical_restriction :
    ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ,
      2 * (n : ℝ) / (n - 1) < b →
      ((n : ℝ) + 1) / ((n : ℝ) - 1) * conjugateExponent a < b →
      ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ, MemLp g a (sphereMeasure n) →
        MemLp (sphericalExtension g) (ENNReal.ofReal b) ∧
        eLpNorm (sphericalExtension g) (ENNReal.ofReal b) volume ≤
          ENNReal.ofReal C * eLpNorm g a (sphereMeasure n) := by
  sorry

end OAI.Analysis.Fourier.LocalSmoothing.Comparator
