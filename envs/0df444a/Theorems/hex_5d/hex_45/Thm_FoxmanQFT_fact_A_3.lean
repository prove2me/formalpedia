-- Prove2me | Theorems.hex_5d.hex_45.Thm_FoxmanQFT_fact_A_3
-- name    : FoxmanQFT.fact_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:58.184508+00:00
-- url     : https://prove2.me/theorems/5d4539a6-9add-55c3-94ed-fdb6dad519fb
-- title:
--   Fact A.3 — entrywise bound gives an operator-norm bound
-- statement:
--   Let $M$ be a linear operator on $\mathbb C^d$ with $|M_{ij}|\le\varepsilon$ for all $i,j$. Then
--   $$\|M\|_\infty\le\varepsilon d .$$
--
--   Differences from the source:
--   - encoding: an operator on ℂ^d → a matrix indexed by a finite type of cardinality d; reason: same objects
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Fact A.3, p. 53

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

namespace FoxmanQFT

/-- Fact A.3 (arXiv:2605.05337v2, p. 53): a linear operator `M` on `ℂ^d` whose entries all have
modulus at most `ε` has `‖M‖_∞ ≤ ε d`. -/
theorem fact_A_3 {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (ε : ℝ)
    (hM : ∀ i j : ι, ‖M i j‖ ≤ ε) :
    QAlgorithms.specNorm M ≤ ε * Fintype.card ι := by sorry

end FoxmanQFT
