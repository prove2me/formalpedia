-- Prove2me | Theorems.hex_6c.hex_7b.Thm_QCapStrongConverse_lemma_13
-- name    : QCapStrongConverse.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:26.699687+00:00
-- url     : https://prove2.me/theorems/6c7b3659-8b87-5988-9e65-9e83dbd9291f
-- title:
--   Lemma 13 — support restoration: entropy corrections $n\delta\log[((\dim B)^2-1)((\dim E)^2-1)]+2nh_2(\delta)$ and $2n\delta\log((\dim B)^2-1)+2nh_2(\delta)$
-- statement:
--   Fix $n\ge1$. Let $\dim B,\dim E\ge2$, and let $\vartheta_{XB^nE^n}$ be a state classical on $X$, which may be one dimensional. Suppose $\mathrm{Tr}[(I-P_i)\vartheta_{XB^nE^n}]\le\delta^2/2$ for every $i$ (where $I-P_i$ acts as $I_X\otimes(I-P_i)$), with $0\le\delta\le1/2$. Then
--   $$H(B^n)_\vartheta-H(E^n)_\vartheta\le Q^{(1)}(\mathcal N^{\otimes n})+n\delta\log[((\dim B)^2-1)((\dim E)^2-1)]+2nh_2(\delta),\qquad(100)$$
--   $$I(X:B^n)_\vartheta\le C^{(1)}(\mathcal N^{\otimes n})+2n\delta\log((\dim B)^2-1)+2nh_2(\delta).\qquad(101)$$
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: a state classical on $X$ → a density operator on `X × ((Fin n → B) × (Fin n → E))` that is block diagonal in the label basis (`IsClassicalOn`), $X$ any finite type; reason: the definition of a c-q state; $|X|=1$ is allowed
--   - encoding: $\mathrm{Tr}[(I-P_i)\vartheta_{XB^nE^n}]$ → $\mathrm{Tr}[(I_X\otimes(I-P_i))\vartheta]$; reason: $P_i$ acts on $B^nE^n$; the paper writes $I_X\otimes$ explicitly in (85) and (92)
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 13, p. 17, Eqs. (100)-(101)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 13 (Support restoration).** arXiv:2609.08998v1, Lemma 13, p. 17, Eqs. (100)–(101).
Fix `n ≥ 1`, `dim B, dim E ≥ 2`, and a state `ϑ_{XBⁿEⁿ}` classical on `X` (`X` may be one
dimensional). If `Tr[(I_X ⊗ (I − P_i))ϑ] ≤ δ²/2` for every site `i`, with `0 ≤ δ ≤ 1/2`, then
`H(Bⁿ)_ϑ − H(Eⁿ)_ϑ ≤ Q^{(1)}(𝒩^{⊗n}) + nδ log[((dim B)² − 1)((dim E)² − 1)] + 2n h₂(δ)` (100) and
`I(X : Bⁿ)_ϑ ≤ C^{(1)}(𝒩^{⊗n}) + 2nδ log((dim B)² − 1) + 2n h₂(δ)` (101). -/
theorem lemma_13 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {X : Type*} [Fintype X] [DecidableEq X]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (n : ℕ) (hn : 1 ≤ n)
    (hB : 2 ≤ Fintype.card B) (hE : 2 ≤ Fintype.card E)
    (ϑ : Matrix (X × ((Fin n → B) × (Fin n → E))) (X × ((Fin n → B) × (Fin n → E))) ℂ)
    (hϑ : IsDensity ϑ) (hcl : IsClassicalOn ϑ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hsupp : ∀ i : Fin n,
      (Matrix.trace (((1 : Matrix X X ℂ) ⊗ₖ (1 - localProj U n i)) * ϑ)).re ≤ δ ^ 2 / 2) :
    vnEntropy (ptraceRight (ptraceLeft ϑ)) - vnEntropy (ptraceLeft (ptraceLeft ϑ)) ≤
        Q1 (tensorPow U n) +
          n * δ * Real.logb 2 (((Fintype.card B : ℝ) ^ 2 - 1) * ((Fintype.card E : ℝ) ^ 2 - 1)) +
          2 * n * binEntropy δ ∧
      mutualInfo (ptraceThird ϑ) ≤
        C1 (tensorPow U n) + 2 * n * δ * Real.logb 2 ((Fintype.card B : ℝ) ^ 2 - 1) +
          2 * n * binEntropy δ := by sorry

end QCapStrongConverse
