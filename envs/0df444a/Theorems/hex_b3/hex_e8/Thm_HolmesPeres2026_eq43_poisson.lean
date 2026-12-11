-- Prove2me | Theorems.hex_b3.hex_e8.Thm_HolmesPeres2026_eq43_poisson
-- name    : HolmesPeres2026.eq43_poisson
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:34:43.54282+00:00
-- url     : https://prove2.me/theorems/b3e81a88-b1fd-5564-a3fe-6e2087379b65
-- title:
--   Equation (4.3), Poisson case
-- statement:
--   For $p(j)=e^{-s\mu}(s\mu)^j/j!$ (the law of $K-1\sim\mathrm{Poisson}(s\mu)$): $s\,\partial_sp(j)=j\,p(j)-(j+1)\,p(j+1)$ for all $j\ge0$ and real $s,\mu$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Lemma 4.1, equation (4.3), case (b) (written for $j=K-1$)

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem eq43_poisson (μ : ℝ) (j : ℕ) (s : ℝ) :
    s * deriv (fun s => poissonP (s * μ) j) s =
      (j : ℝ) * poissonP (s * μ) j - ((j : ℝ) + 1) * poissonP (s * μ) (j + 1) := by sorry

end HolmesPeres2026
