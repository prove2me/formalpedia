-- Prove2me | Theorems.hex_ae.hex_34.Thm_PPTCost_lemma_2
-- name    : PPTCost.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:36.374864+00:00
-- url     : https://prove2.me/theorems/ae3473ee-590d-5138-8061-be797419f386
-- title:
--   Lemma 2 — every Werner state has positive semidefinite bi-negativity $|\rho^\Gamma|^\Gamma\ge0$ (with the proof's explicit formula)
-- statement:
--   For every $d\ge2$ and every $p\in[0,1]$, the Werner state $\rho_p=p\frac{\mathbb 1-F}{d(d-1)}+(1-p)\frac{\mathbb 1+F}{d(d+1)}$ on $\mathbb C^d\otimes\mathbb C^d$ has positive semidefinite bi-negativity:
--   $$|\rho_p^\Gamma|^\Gamma\ \ge\ 0,$$
--   where $\Gamma$ is the partial transpose on the second factor and $|X|=(X^\dagger X)^{1/2}$. Explicitly, as computed in the proof,
--   $$|\rho_p^\Gamma|^\Gamma=q\Bigl(\mathbb 1-\frac Fd\Bigr)+\frac{|q+r|}{d}\,F,\qquad q=\frac{p}{d(d-1)}+\frac{1-p}{d(d+1)},\quad r=\frac{1-p}{d+1}-\frac{p}{d-1}.$$
--
--   Differences from the source:
--   - encoding: any Werner state in a d × d-dimensional system → d ≥ 2 and p ∈ [0, 1] in the family ρ_p of the proof; reason: the family's denominator d(d−1) vanishes at d = 1; every Werner state is some ρ_p with p ∈ [0, 1]
--   - generalization: |ρ^Γ|^Γ ≥ 0 → |ρ_p^Γ|^Γ ≥ 0 and |ρ_p^Γ|^Γ = q(𝟙 − F/d) + (|q + r|/d) F; reason: the identity is the proof's displayed formula (source atom lemma-2.formula); the item still contains the lemma's positivity claim verbatim
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, Lemma 2, p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16
import Definitions.hex_d1.hex_76.Def_PPTCost_Werner

open QAlgorithms.Papers.Independent.Extend50.P16 (binegativity)

open scoped ComplexOrder

namespace PPTCost

/-- **Lemma 2 (arXiv:quant-ph/0207146v1, p. 3).** For every `d ≥ 2` and every Werner state
`ρ_p = p(𝟙 − F)/(d(d−1)) + (1 − p)(𝟙 + F)/(d(d+1))`, `p ∈ [0, 1]`, on `ℂ^d ⊗ ℂ^d`, the
bi-negativity `|ρ_p^Γ|^Γ` is positive semidefinite; explicitly (proof of Lemma 2)
`|ρ_p^Γ|^Γ = q(𝟙 − F/d) + (|q + r|/d) F` with `q = p/(d(d−1)) + (1−p)/(d(d+1))` and
`r = (1−p)/(d+1) − p/(d−1)`. -/
theorem lemma_2 (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binegativity (wernerState d p)).PosSemidef ∧
      binegativity (wernerState d p) =
        ((p / ((d : ℝ) * ((d : ℝ) - 1)) + (1 - p) / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) •
            (1 - ((1 / (d : ℝ) : ℝ) : ℂ) • flipOp d) +
          ((|p / ((d : ℝ) * ((d : ℝ) - 1)) + (1 - p) / ((d : ℝ) * ((d : ℝ) + 1)) +
              ((1 - p) / ((d : ℝ) + 1) - p / ((d : ℝ) - 1))| / (d : ℝ) : ℝ) : ℂ) •
            flipOp d := by sorry

end PPTCost
