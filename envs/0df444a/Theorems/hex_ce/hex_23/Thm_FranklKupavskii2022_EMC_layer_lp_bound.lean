-- Prove2me | Theorems.hex_ce.hex_23.Thm_FranklKupavskii2022_EMC_layer_lp_bound
-- name    : FranklKupavskii2022.EMC.layer_lp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:07.942131+00:00
-- url     : https://prove2.me/theorems/ce230ba4-35a5-5880-ac5b-6302fc307e9b
-- title:
--   Linear-programming bound on an initial family through its layers
-- statement:
--   Let $m,k,s$ be integers with $k\ge2$, $s\ge1$, and let $\mathcal G\subseteq\binom{[m]}{k}$ be an initial family whose shadow satisfies $\nu(\partial\mathcal G)\le s$. Then for every real $\mu\ge0$,
--   $$|\mathcal G|\le\mu\, s\,|\partial\mathcal G|+\sum_{i=1}^{k-1}\max\Bigl\{0,\;1-\mu\,\frac{i+1}{i}\Bigr\}\,U_i,\qquad U_i=\binom{i(s+1)-1}{i+1}\binom{m+1-(i+1)(s+1)}{k-i-1}.$$
--
--   The proof splits $\mathcal G=\bigsqcup_{i=1}^{k-1}\mathcal G_i$ into the layers of Corollary 7, uses Lemma 8 ($|\partial_{res}\mathcal G_i|\ge\frac{i+1}{is}|\mathcal G_i|$, with disjoint restricted shadows contained in $\partial\mathcal G$) and the counting bound $|\mathcal G_i|\le U_i$ of (51). The right-hand side is the value of the dual of the linear program in the layer sizes with dual multiplier $\mu$; this is how the appendix of the paper obtains its bound on $|\mathcal F(\emptyset)|$.
--
--   **Formalization Note.** $U_i$ is the platform definition `layerBound m s k i`; the sum runs over $i\in[1,k)$.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Corollary 7 and Lemma 8 (pp. 4–5), Appendix §10.1 eq. (51)

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP
open FinsetFamily

namespace FranklKupavskii2022.EMC

theorem layer_lp_bound (m k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) (G : Finset (Finset ℕ))
    (hG : G ⊆ (Finset.Icc 1 m).powersetCard k) (hinit : IsInitial m k G)
    (hν : matchingNumber (∂ G) ≤ s) (μ : ℝ) (hμ : 0 ≤ μ) :
    (G.card : ℝ) ≤ μ * s * ((∂ G).card : ℝ) +
      ∑ i ∈ Finset.Ico 1 k, max 0 (1 - μ * ((i : ℝ) + 1) / i) * (layerBound m s k i : ℝ) := by sorry

end FranklKupavskii2022.EMC
