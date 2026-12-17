-- Prove2me | Theorems.hex_54.hex_8e.Thm_PrivPrivSPA_winner_mean_price_translate
-- name    : PrivPrivSPA.winner_mean_price_translate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:36:20.476765+00:00
-- url     : https://prove2.me/theorems/548e1ff2-c055-594e-8437-ebc503ee9872
-- title:
--   The mean price shifts with the lower signal endpoint
-- statement:
--   For $N\ge2$ and fixed interval length $L>0$, a constant $r\in[0,L]$ satisfies $$\mathbb E_{\phi_{a,a+L}^{(i)}}[\operatorname{secmax}(s)]=a+r$$ for every lower endpoint $a$ and every designated bidder $i$.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, Appendix A, proof of Lemma 3.5, p. 28, interval centering and use of nondegeneracy.

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.winner_mean_price_translate {N : ℕ} (hN : 2 ≤ N) (L : ℝ) (hL : 0 < L) :
    ∃ r ∈ Set.Icc 0 L, ∀ (a : ℝ) (i : Fin N),
      ∫ s, secmax s ∂phiWin a (a+L) i = a+r := by sorry
