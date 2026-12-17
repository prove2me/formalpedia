-- Prove2me | Theorems.hex_81.hex_61.Thm_Young_Hybrid_archSep
-- name    : Young.Hybrid.archSep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:17:45.300595+00:00
-- url     : https://prove2.me/theorems/81619275-7d47-5046-af33-277bb2a62373
-- title:
--   Archimedean separation of variables
-- statement:
--   **Archimedean separation of variables** (Young, Lemma 4.3, in the $L¹$ form used later). For $0 < \sigma _0 \le  \sigma  \le  1/2$, a smooth $\varphi $ with $|\varphi |, |\varphi '|, |\varphi ″| \le  M_\varphi $, supported where $|x| \le  2$ and $T' \le  2(1 + T'|x|)$, and $T' \ge  1$, the function $f(r) = \gamma _s(r) \varphi (r/T')$ satisfies $f(r) = \int  e(ur) 𝓕f(u) du$ with $\int  |𝓕f| \le  C M_\varphi  (1 + |y|)^5 (T')^{2\sigma -1}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ArchSep`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ArchSep.lean#L225-L340

import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.archSep {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ → ℝ) (Mφ T' σ y : ℝ), ContDiff ℝ ∞ φ →
      (∀ x, |φ x| ≤ Mφ ∧ |deriv φ x| ≤ Mφ ∧ |deriv (deriv φ) x| ≤ Mφ) →
      (∀ x ∈ tsupport φ, |x| ≤ 2 ∧ T' ≤ 2 * (1 + T' * |x|)) → 1 ≤ T' → σ₀ ≤ σ → σ ≤ 1 / 2 →
      Integrable (𝓕 (gfLoc (σ + y * Complex.I) φ T')) ∧
      (∀ r, gfLoc (σ + y * Complex.I) φ T' r =
        ∫ u, 𝐞 (inner ℝ u r) • 𝓕 (gfLoc (σ + y * Complex.I) φ T') u) ∧
      ∫ u, ‖𝓕 (gfLoc (σ + y * Complex.I) φ T') u‖ ≤
        C * Mφ * (1 + |y|) ^ 5 * T' ^ (2 * σ - 1) := by sorry
