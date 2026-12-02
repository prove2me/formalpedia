-- Prove2me | Theorems.hex_b4.hex_86.Thm_HighUncertHT_Game_Kn_bounded
-- name    : HighUncertHT.Game.Kn_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:08:32.917567+00:00
-- url     : https://prove2.me/theorems/b486553c-f018-52dc-a5c9-4e8114287f9b
-- title:
--   The prelimit sets $K^{\ell n}$ are uniformly bounded
-- statement:
--   Consider the model's uncertainty classes $\Pi^{\ell n}$ ($n\in\mathbb N$, $\ell=1,\dots,L$). For a job-size distribution $\pi$ with mean $\xi^\pi$ and variance $(\sigma^\pi)^2$, write $b^{\pi\ell n}=n^{1/2}(\xi^\pi-1/\mu^\ell)$ for its prelimit drift and $q^\pi=\tfrac12(\sigma^\pi)^2$ for its half variance. Let
--
--   $$
--   K^{\ell n}=\{(b^{\pi\ell n},q^\pi):\pi\in\Pi^{\ell n}\}\subset\mathbb R^2
--   $$
--
--   be the prelimit drift/variance sets of Assumption 1.2.
--
--   **Claim.** The sets $K^{\ell n}$ are uniformly bounded: there is a constant $B<\infty$ such that
--
--   $$
--   |b|\le B\quad\text{and}\quad |q|\le B\qquad\text{for all } n,\ \ell \text{ and } (b,q)\in K^{\ell n}.
--   $$
--
--   The paper derives this (p. 18, just before (26)) from compactness of the limit sets $K^\ell$ and the Hausdorff convergence $K^{\ell n}\to K^\ell$ of Assumption 1.2; the finitely many systems before the convergence takes effect are controlled by the uniform fourth-moment bound of Assumption 1.1. It is the source of the bounds $\|\hat Y^{\ell n}\|_t\le ct$ in (26) and of the uniform second-moment bound on centered job sizes used in Lemma 6, and hence in Lemmas 3–5.
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the High-Uncertainty Heavy Traffic Regime, arXiv:2204.05733v1, p. 18, sentence before (26): 'By compactness of K^ℓ and the convergence K^{ℓn} → K^ℓ in d_H, the sets K^{ℓn} are uniformly bounded'; Assumptions 1.1–1.2, p. 8

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting

namespace HighUncertHT.Game

/-- p. 18 (before (26)): by compactness of `K^ℓ` and the Hausdorff convergence `K^{ℓn} → K^ℓ`,
the prelimit sets `K^{ℓn} = {(b^{πℓn}, q^π) : π ∈ Π^{ℓn}}` are uniformly bounded. -/
theorem Kn_bounded {L : ℕ} (S : Setting L) :
    ∃ B : ℝ, ∀ n : ℕ, ∀ ℓ : Fin L, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B := by sorry

end HighUncertHT.Game
