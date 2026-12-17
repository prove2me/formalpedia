-- Prove2me | Theorems.hex_65.hex_0e.Thm_ManyBodyChirality_lemma_1
-- name    : ManyBodyChirality.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:27.04364+00:00
-- url     : https://prove2.me/theorems/650e3702-0495-56de-91e4-7278879c31a5
-- title:
--   Lemma 1 — factorization $\mathcal A_d^{(k)}\simeq\boxtimes_j\mathcal A_{d_j}^{(ke_j)}$
-- statement:
--   Let $d\ge1$ have prime factorization $d=\prod_j p_j^{m_j}$, and put $d_j=p_j^{m_j}$, $e_j=d/d_j$. For every integer $k$,
--   $$\mathcal A_d^{(k)}\simeq\boxtimes_j\mathcal A_{d_j}^{(ke_j)} ,$$
--   an isomorphism of anyon theories (a group isomorphism $\mathbb Z_d\cong\prod_j\mathbb Z_{d_j}$ carrying the spins).
--
--   The factorization reduces mirror invariance of $\mathbb Z_d^{(k)}$ to prime powers (Theorem 1).
--
--   Differences from the source:
--   - encoding: the factors $j$ of $d=\prod_jp_j^{m_j}$ → the prime factors $p$ of $d$ with $m_p$ the multiplicity of $p$; reason: same factors
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 19, Lemma 1, eq. (47) (proof p. 62)

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

namespace ManyBodyChirality

/-- **Lemma 1 (Factorization)** (arXiv:2606.20472v1, p. 19, eq. (47); proof p. 62). For every
`d ≥ 1` with prime-power factorization `d = ∏_j d_j`, `d_j = p_j^{m_j}`, `e_j = d / d_j`, and every
integer `k`: `A_d^{(k)} ≃ ⊠_j A_{d_j}^{(k e_j)}`. -/
theorem lemma_1 (d : ℕ) (hd : 0 < d) (k : ℤ) :
    (Zkd d k).Iso (AnyonTheory.piTensor fun p : d.primeFactors =>
      Zkd ((p : ℕ) ^ d.factorization p) (k * ((d / (p : ℕ) ^ d.factorization p : ℕ) : ℤ))) := by sorry

end ManyBodyChirality
