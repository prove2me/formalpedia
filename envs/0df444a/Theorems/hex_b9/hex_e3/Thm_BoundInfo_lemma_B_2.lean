-- Prove2me | Theorems.hex_b9.hex_e3.Thm_BoundInfo_lemma_B_2
-- name    : BoundInfo.lemma_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:18.169761+00:00
-- url     : https://prove2.me/theorems/b9e33e90-8feb-5468-a902-608dbf621ac4
-- title:
--   Lemma B.2 (erasure identity): $I(U;\mathrm{BEC}_\epsilon(L))=(1-\epsilon)\,I(U;L)$
-- statement:
--   For every finite $U$ and $L$, every law of $(U,L)$ and every $0\le\epsilon\le1$: if $Z=\mathrm{BEC}_\epsilon(L)$ is produced from $L$ by the erasure channel (so the erasure event is independent of $(U,L)$), then $I(U;Z)=(1-\epsilon)\,I(U;L)$ (bits).
--
--   Differences from the source:
--   - generalization: L a bit (BEC_ϵ transmits its input bit, p. 8) → L any finite type, Z ∈ Option L; reason: the chain-rule proof of p. 9 never uses |L| = 2; L = Fin 2 is the source's case
--   - encoding: Z = BEC_ϵ(L) with the erasure event independent of (U, L) → Z produced from L by the channel bec ε (pushChannel), with 0 ≤ ε ≤ 1; reason: a channel acting on L uses fresh randomness; ϵ is a probability
--   - encoding: random variables and channels of the paper → laws and stochastic matrices as real functions on finite types with IsLaw / IsChannel hypotheses; reason: Lean representation; same objects
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Lemma B.2, p. 9

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Lemma B.2 (Erasure identity), arXiv:2607.25838v2, p. 9: if `Z = BEC_ϵ(L)` and the erasure
event is independent of `(U, L)`, then `I(U;Z) = (1 − ϵ) I(U;L)`. Here `Z` is produced from `L` by
the channel `BEC_ϵ` (so the erasure is fresh randomness), for every finite `U`, every finite `L`
and every law of `(U, L)`. -/
theorem lemma_B_2 {U L : Type*} [Fintype U] [Fintype L] (p : U × L → ℝ) (hp : IsLaw p)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    mutualInfo (pushChannel p (bec ε)) = (1 - ε) * mutualInfo p := by sorry

end BoundInfo
