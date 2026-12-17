-- Prove2me | Theorems.hex_7f.hex_03.Thm_PrivPrivSPA_average_phiWin
-- name    : PrivPrivSPA.average_phiWin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:29:12.590006+00:00
-- url     : https://prove2.me/theorems/7f036944-573c-5057-9844-b0459b744dd9
-- title:
--   Uniform winner-region laws average to the independent uniform signal law
-- statement:
--   For $N\ge2$ and $a<b$, let $\phi^{(i)}$ be normalized Lebesgue measure on the portion of $(a,b)^N$ on which bidder $i$ has the highest signal. Then $$N^{-1}\sum_i\phi^{(i)}=\operatorname{Unif}(a,b)^{\otimes N}.$$ Thus mixing the local signal laws gives the desired independent signals.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, proof of Lemma 3.6, p. 29, signal-marginal identity.

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.average_phiWin {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) (hab : a < b) :
    (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, phiWin a b i = Measure.pi (fun _ : Fin N => uniformIoo a b) := by sorry
