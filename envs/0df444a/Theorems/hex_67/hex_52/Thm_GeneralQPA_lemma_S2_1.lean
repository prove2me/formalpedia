-- Prove2me | Theorems.hex_67.hex_52.Thm_GeneralQPA_lemma_S2_1
-- name    : GeneralQPA.lemma_S2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:24.292515+00:00
-- url     : https://prove2.me/theorems/6752232f-dfd7-5af5-8c37-9b5e529017d3
-- title:
--   Lemma S2.1 — one-site marginal of an extremal channel as an $F^2$-mixture of single-output channels
-- statement:
--   Let $[\varsigma]=[\varsigma_1,\dots,\varsigma_d]$ be a Young diagram, $m\ge1$, and let $[\lambda]$ be a valid environment irrep, i.e. the Littlewood–Richardson coefficient $c^{(1\cdots m)\,[\lambda]}_{[\varsigma]}$ equals $1$ ($\lambda_i=\varsigma_i-m_i$ with $0\le m_i\le\varsigma_i-\varsigma_{i+1}$, $\varsigma_{d+1}=-\infty$, $\sum_i m_i=m$). Write $T^{[\varsigma]\xrightarrow{[\lambda]}(1\cdots m)}(X)=\operatorname{Tr}_{[\lambda]}\big(W X W^\dagger\big)$ for the extremal channel on operators $X$ of the Weyl module $W_{[\varsigma]}$, where $W:W_{[\varsigma]}\to W_{[\lambda]}\otimes W_{[m]}$ is the $SU(d)$-intertwining isometry into the totally symmetric output. Then the marginal on the first output site decomposes as
--
--   $$\operatorname{Tr}_{2,\dots,m}\Big(T^{[\varsigma]\xrightarrow{[\lambda]}(1\cdots m)}(X)\Big)=\sum_{i=1}^d F_i^2\;T^{[\varsigma]\xrightarrow{[\varsigma-e_i]}[1]}(X),$$
--
--   with the F-symbols $F_i=\sqrt{\tfrac1m\,\prod_{j=1}^d(\varsigma_i-\lambda_j+j-i)\big/\prod_{j\ne i}(\varsigma_i-\varsigma_j+j-i)}$ when $[\varsigma-e_i]$ is a valid diagram and $F_i=0$ otherwise.
--
--   This identity reduces every one-site utility to all-site utilities of single-output channels; it is the basis of the one-site analysis and of the optimality results.
--
--   **Formalization Note** Weyl modules are the published Schur modules (mixed diagrams shifted to ordinary ones, which carry the same $SU(d)$ irrep); the extremal channel uses any $SU(d)$-equivariant isometry, which is unique up to a phase, so the channel is well defined.
--
--   Differences from the source:
--   - encoding: the Stinespring isometry W^{[ς]→[λ][m]} given by the inverse CG transform (Condon–Shortley phases) → any SU(d)-equivariant isometry W_[ς] → W_[m] ⊗ W_[λ] on the published Schur modules (a mixed diagram is replaced by its uniform shift to an ordinary diagram); reason: the Littlewood–Richardson coefficient is 1, so the isometry is unique up to a phase and the channel does not depend on it; uniform shifts give the same SU(d) irrep (Section S1 B a)
--   - encoding: c^{(1⋯m)[λ]}_{[ς]} = 1 → IsValidEnv: λ_i = ς_i − m_i, 0 ≤ m_i ≤ ς_i − ς_{i+1}, Σ m_i = m; reason: the Pieri rule as stated by the paper on p. 22 (PDF 22)
--   - encoding: outputs T^{[ς]→[ς−e_i]→[1]} on H → the m = 1 output on H^{⊗1} read through the one-site marginal; reason: H^{⊗1} = H; the marginal of a one-site operator is the operator itself
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S2.1, p. 7 (PDF 23)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S2.1 (arXiv:2605.21570v2, p. 7, PDF 23). For a Young diagram `[ς]`, `m ≥ 1` and a valid
environment `[λ]` (`c^{(1⋯m) [λ]}_{[ς]} = 1`), the one-site marginal of the extremal channel is the
`F²`-weighted mixture of the single-output extremal channels, Eq. (S18), with the F-symbols of
Eq. (S19). -/
theorem lemma_S2_1 {d : ℕ} (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m)
    (hlam : IsValidEnv ς lam m) (X : Matrix (WeylIdx ς) (WeylIdx ς) ℂ) :
    oneSiteMarginal (sectorChannel ς lam m X) =
      ∑ i : Fin d, ((fSymbol ς lam m i ^ 2 : ℝ) : ℂ) •
        oneSiteMarginal (sectorChannel ς (ς - unitVec i) 1 X) := by sorry

end GeneralQPA
