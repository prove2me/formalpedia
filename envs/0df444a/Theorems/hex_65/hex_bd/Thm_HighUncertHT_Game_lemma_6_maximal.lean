-- Prove2me | Theorems.hex_65.hex_bd.Thm_HighUncertHT_Game_lemma_6_maximal
-- name    : HighUncertHT.Game.lemma_6_maximal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:16:54.255041+00:00
-- url     : https://prove2.me/theorems/65bd08fb-e9d2-57bd-8b83-de06e21c2ad2
-- title:
--   Lemma 6: $\mathbb E\|\hat X^{\ell n}\|_t^2\le ct$
-- statement:
--   Fix the $n$-th system and an admissible control $a^n$ of the adversary. For $k\ge1$ let $J^{\ell n}_k$ be the size of the $k$-th type-$\ell$ job, and let $\xi^{\ell n}_k$ be the mean of the distribution $\pi^{\ell n}_k\in\Pi^{\ell n}$ the adversary chose for it. Define the scaled centered arrival-work process
--
--   $$
--   \hat X^{\ell n}_s=\frac1{\sqrt n}\sum_{k=1}^{\lfloor ns\rfloor}\big(J^{\ell n}_k-\xi^{\ell n}_k\big),\qquad s\ge0,
--   $$
--
--   and write $\|g\|_t=\sup_{0\le s\le t}|g(s)|$.
--
--   **Claim (Lemma 6, part 2, first estimate).** There is a constant $c<\infty$ such that for all $n\ge1$, $t\ge0$, all admissible controls $a^n$ and all types $\ell$,
--
--   $$
--   \mathbb E\big[\|\hat X^{\ell n}\|_t^2\big]\le c\,t .
--   $$
--
--   In the paper this follows from the martingale property of $\hat X^{\ell n}$ (Lemma 6.1), the uniform bound on second moments of centered job sizes, and Doob's $L^2$ maximal inequality. It is the main probabilistic input of Lemma 3 ($\mathbb E\|\hat W^{tot,n}\|_t^2,\ \mathbb E\|\hat Q^{tot,n}\|_t^2\le c(t+1)^2$) and of the tightness arguments behind Lemmas 4 and 5.
--
--   **Formalization Note** $J^{\ell n}_k$ and $\pi^{\ell n}_k$ are read off the 0-based control path `f.ctrlPath ω` (entry $i$ is epoch $i+1$). The expectation is a lower Lebesgue integral of the $[0,\infty]$-valued sup norm under the Ionescu–Tulcea law of the control.
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the High-Uncertainty Heavy Traffic Regime, arXiv:2204.05733v1, pp. 18–19, Lemma 6 part 2 (first estimate E[‖X̂^{ℓn}‖²_t] ≤ ct), with (25) for the definition of X^{ℓn} and its proof (28)–(29)

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control

namespace HighUncertHT.Game

open MeasureTheory
open scoped ENNReal

/-- Lemma 6.2, p. 19 (first estimate): for the scaled centered arrival-work process
`X̂^{ℓn}_s = n^{-1/2} Σ_{k=1}^{⌊ns⌋} (J^{ℓn}_k - ξ^{ℓn}_k)`, there is a constant `c` such that
`𝔼‖X̂^{ℓn}‖²_t ≤ c t` for all `n ≥ 1`, `t ≥ 0`, controls `aⁿ` and types `ℓ`. Here `J^{ℓn}_k` and
`ξ^{ℓn}_k = mean π^{ℓn}_k` are read off the control path (0-based: entry `i` is epoch `i + 1`). -/
theorem lemma_6_maximal {L : ℕ} (S : Setting L) :
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → ∀ f : AdversaryControl S n, ∀ ℓ : Fin L,
      ∫⁻ ω, supNorm (fun s => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * s⌋₊,
          ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))) t ^ 2 ∂f.law ≤
        ENNReal.ofReal (c * t) := by sorry

end HighUncertHT.Game
