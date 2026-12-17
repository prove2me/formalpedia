-- Prove2me | Theorems.hex_bd.hex_c3.Thm_BoundInfo_lemma_B_3
-- name    : BoundInfo.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:19.221172+00:00
-- url     : https://prove2.me/theorems/bdc34ed8-ae32-52eb-98a7-4267002ab058
-- title:
--   Lemma B.3 (BSC strong data processing): $I(U;J)\le(1-2\delta)^2I(U;L)$
-- statement:
--   For every finite $U$, every law of $(U,L)$ with $L\in\{0,1\}$, and every $0\le\delta\le\frac12$ (both endpoints included): if $J=L\oplus N$ with $N\sim\mathrm{Bern}(\delta)$ independent of $(U,L)$, i.e. $J$ is produced from $L$ by $\mathrm{BSC}_\delta$, then $I(U;J)\le(1-2\delta)^2\,I(U;L)$.
--
--   Differences from the source:
--   - encoding: J = L ⊕ N with N ∼ Bern(δ) independent of (U, L) → J produced from L by the channel bsc δ (pushChannel); reason: the same joint law of (U, J)
--   - encoding: random variables and channels of the paper → laws and stochastic matrices as real functions on finite types with IsLaw / IsChannel hypotheses; reason: Lean representation; same objects
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Lemma B.3, p. 9

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Lemma B.3 (BSC strong data-processing inequality), arXiv:2607.25838v2, p. 9: for
`L ∈ {0,1}`, `J = L ⊕ N` with `N ∼ Bern(δ)` independent of `(U, L)` and `0 ≤ δ ≤ 1/2`,
`I(U;J) ≤ (1 − 2δ)² I(U;L)`. -/
theorem lemma_B_3 {U : Type*} [Fintype U] (p : U × Fin 2 → ℝ) (hp : IsLaw p)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    mutualInfo (pushChannel p (bsc δ)) ≤ (1 - 2 * δ) ^ 2 * mutualInfo p := by sorry

end BoundInfo
