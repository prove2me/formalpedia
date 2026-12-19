-- Prove2me | Theorems.hex_79.hex_44.Thm_RobustTrust_lemma_7
-- name    : RobustTrust.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:15.576789+00:00
-- url     : https://prove2.me/theorems/7944b7c5-379c-54cc-9d6b-a9a21d7cf429
-- title:
--   Lemma 7 — every α ∈ [1/N, 1/2] is MVA(Π) for some Π
-- statement:
--   For every $N\ge2$ and $\alpha\in[1/N,1/2]$ there are $K$ and a row-stochastic $N\times K$ matrix $\Pi$ with $\mathrm{MVA}(\Pi)=\alpha$.
--
--   Differences from the source:
--   - encoding: constraint (17) D(Π)G = 0 and uninformativeness (14) of ΠG(B) → all rows of ΠG (resp. ΠG(B)) are equal (RowsEqual); reason: the rows of D(Π)G are the differences of rows of ΠG; equivalent conditions
--   - encoding: MVA(Π), Λ(Π) as maxima (attained) → real suprema of the feasible α (MVA over α ∈ [0, 1]); reason: the feasible sets are nonempty and bounded by 1 for K ≥ 1; attainment is not used in the statement
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 7, p. 57 (PDF 58)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 7 (arXiv:2602.09490v3, Lemma 7, p. 57 (PDF 58)). For any `N ≥ 2` and
`α ∈ [1/N, 1/2]`, there exist `K` and a row-stochastic `N × K` matrix `Π` with `MVA(Π) = α`. -/
theorem lemma_7 (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : α ∈ Icc (1 / (n : ℝ)) (1 / 2)) :
    ∃ (k : ℕ) (Pm : Matrix (Fin n) (Fin k) ℝ), IsRowStochastic Pm ∧ mvaMat Pm = α := by sorry

end RobustTrust
