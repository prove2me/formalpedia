-- Prove2me | Theorems.hex_72.hex_c2.Thm_PersuadeLearn_lemma_4
-- name    : PersuadeLearn.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:49.785709+00:00
-- url     : https://prove2.me/theorems/72c2dd97-8038-58e9-8a9e-592bfdefba5c
-- title:
--   Lemma 4 — random walks on a grid are Blackwell order preserving
-- statement:
--   For every grid $\Gamma$: (a) some probability kernel on $[0,1]$ that agrees with the random-walk kernel on $\Gamma$ is Blackwell order preserving; (b) consequently, for every kernel $\sigma$ representing the random walk on $\Gamma$, every initial law supported on $\Gamma$ and every horizon, the martingale with $\sigma_t=\sigma$ is Blackwell order preserving.
--
--   Differences from the source:
--   - reading: random-walk kernel defined only on Γ; Definition 1 concerns kernels on [0,1] → (a) asserts a Blackwell order preserving version on [0,1]; (b) is Definition 1 with footnote 6; reason: a version is what footnote 6 requires
--   - generalization: random walk started at a grid point (X_0 = z_i, p. 11; X_1 ∼ δ_{z_j}, p. 19) → any initial probability law supported on Γ; reason: a Dirac law at a grid point is a special case
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 4, p. 12 (PDF 12); proof p. 34

import Mathlib
import Definitions.hex_ee.hex_84.Def_PersuadeLearn_BlackwellPreserving
import Definitions.hex_e5.hex_d9.Def_PersuadeLearn_Grid

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 4 (arXiv:2407.13964v1, Lemma 4, p. 12 (PDF 12); proof p. 34). A martingale induced by
a random walk on a grid is Blackwell order preserving: (a) some probability kernel on `[0, 1]`
that agrees with the random-walk kernel on `Γ` is Blackwell order preserving, and hence (b) for
every kernel `σ` representing the random walk on `Γ`, every initial law supported on `Γ` and
every horizon, the martingale with `σ_t = σ` is Blackwell order preserving (Definition 1 with
footnote 6).

**Formalization Note.** The paper defines the random-walk kernel only on `Γ`; Definition 1 needs
a kernel on `[0, 1]`, hence the version in (a). The paper's random walk starts at a grid point
(`X_0 = z_i`, p. 11; `X_1 ∼ δ_{z_j}`, p. 19); (b) allows any initial law supported on `Γ`. -/
theorem lemma_4 (Γ : Grid) (hΓ : Γ.WF) :
    (∃ σ : Kernel Belief Belief, IsRandomWalkKernel Γ σ ∧ IsBlackwellPreserving σ) ∧
    ∀ σ : Kernel Belief Belief, IsRandomWalkKernel Γ σ →
      ∀ μ₁ : Measure Belief, IsProbabilityMeasure μ₁ → μ₁ Γ.ptsᶜ = 0 →
        ∀ T : ℕ∞, IsBlackwellPreservingMartingale μ₁ (fun _ => σ) T := by sorry

end PersuadeLearn
