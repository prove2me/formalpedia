-- Prove2me | Theorems.hex_73.hex_a8.Thm_UntelegraphableEnc_lemma_6
-- name    : UntelegraphableEnc.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:00:29.448691+00:00
-- url     : https://prove2.me/theorems/73a8b8d4-8514-570d-91e2-5da91298341f
-- title:
--   Lemma 6 — relative-error bound for mixed Haar moments of orthogonal flat states
-- statement:
--   **Lemma 6.** Let $P\in B(\mathbb C^{d^k})$ with $0\le P\le I$, and let $\sigma_1,\dots,\sigma_n\in B(\mathbb C^d)$ be orthogonal states ($\sigma_i\sigma_j=0$ for $i\ne j$) with $\|\sigma_i\|\le\varepsilon$. Let $k=\sum_{i=1}^nk_i$ and suppose $k^2\le1/\varepsilon$. Then
--   $$\Big|\int\operatorname{Tr}\big[P\cdot(U\sigma_1U^*)^{\otimes k_1}\otimes\cdots\otimes(U\sigma_nU^*)^{\otimes k_n}\big]\,dU-\frac{\operatorname{Tr}[P]}{d^k}\Big|\le\frac{\operatorname{Tr}[P]}{d^k}\,7k^2\varepsilon ,$$
--   with $dU$ the normalised Haar measure on $U(d)$ and $\|\cdot\|$ the operator norm.
--
--   Differences from the source:
--   - encoding: the $k$ tensor factors $(U\sigma_1U^*)^{\otimes k_1}\otimes\cdots\otimes(U\sigma_nU^*)^{\otimes k_n}$ → a tensor product indexed by the pairs $(i,j)$, $j<k_i$, the factor $(i,j)$ being $U\sigma_iU^*$, with $P$ on the same index set; reason: a relabelling of the $k$ factors in the printed order
--   - encoding: "orthogonal states" → $\sigma_i\sigma_j=0$ for $i\ne j$; reason: for positive semidefinite operators this is equivalent to $\operatorname{Tr}(\sigma_i\sigma_j)=0$
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Lemma 6, p. 19

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_11.hex_16.Def_UntelegraphableEnc_Basic

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Lemma 6** (arXiv:2510.00903v1, Lemma 6, p. 19). Let `P ∈ B(ℂ^{d^k})` with `0 ≤ P ≤ I`, and let
`σ_1, …, σ_n ∈ B(ℂ^d)` be orthogonal states with `‖σ_i‖ ≤ ε`. Let `k = Σ_{i=1}^n k_i` and suppose
`k² ≤ 1/ε`. Then
`|∫ Tr[P · (Uσ_1U*)^{⊗k_1} ⊗ ⋯ ⊗ (Uσ_nU*)^{⊗k_n}] dU − Tr[P]/d^k| ≤ (Tr[P]/d^k) 7k²ε`.

The `k` tensor factors are indexed by `Σ i, Fin (k_i)` (factor `(i, j)` carries `Uσ_iU*`);
orthogonality is `σ_i σ_j = 0` for `i ≠ j`; `dU` is the normalised Haar measure on `U(d)`. -/
theorem lemma_6 (d n : ℕ) (ks : Fin n → ℕ)
    (P : Matrix ((Σ i, Fin (ks i)) → Fin d) ((Σ i, Fin (ks i)) → Fin d) ℂ)
    (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (σ : Fin n → Matrix (Fin d) (Fin d) ℂ) (hσ : ∀ i, IsDensity (σ i))
    (horth : ∀ i j, i ≠ j → σ i * σ j = 0) (ε : ℝ) (hε : ∀ i, opNorm (σ i) ≤ ε)
    (hk : ((∑ i, ks i : ℕ) : ℝ) ^ 2 ≤ 1 / ε) :
    |∫ U, ((P * piKron (fun j : (Σ i, Fin (ks i)) => (U : Matrix (Fin d) (Fin d) ℂ) * σ j.1 *
          star (U : Matrix (Fin d) (Fin d) ℂ))).trace).re
        ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin d)) -
        (P.trace).re / (d : ℝ) ^ (∑ i, ks i)| ≤
      (P.trace).re / (d : ℝ) ^ (∑ i, ks i) * (7 * ((∑ i, ks i : ℕ) : ℝ) ^ 2 * ε) := by sorry

end UntelegraphableEnc
