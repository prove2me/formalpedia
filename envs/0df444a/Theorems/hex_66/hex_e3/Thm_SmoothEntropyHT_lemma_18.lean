-- Prove2me | Theorems.hex_66.hex_e3.Thm_SmoothEntropyHT_lemma_18
-- name    : SmoothEntropyHT.lemma_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:27.548636+00:00
-- url     : https://prove2.me/theorems/66e3f565-0535-51cd-b9ac-f61b32554a4d
-- title:
--   Lemma 18 — quasi-convexity of $\chi^*_{\max,\varepsilon}$ in the channel
-- statement:
--   For channels $W_i:X\to D(H_B)$, $i=1,\dots,r$, a probability distribution $\{\gamma_i\}_{i=1}^r$ and every $\varepsilon\in[0,1]$,
--   $$\chi^*_{\max,\varepsilon}\Big(\sum_i\gamma_iW_i\Big)\le\max_i\chi^*_{\max,\varepsilon}(W_i)\qquad(29).$$
--
--   Differences from the source:
--   - encoding: max_i over i = 1..r → iSup over Fin r in EReal; reason: finite nonempty index set (the weights sum to 1)
--   - encoding: the classical register H_X with orthonormal basis {|x>}, x in X → the span of |x> for x in the support of p; reason: the vectors with p(x) = 0 do not enter rho_XB(p), and the divergences do not depend on the embedding
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: the capacities with values in [-inf, +inf] (log 0 = -inf, +inf off support) → the capacities valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Lemma 18, p. 10

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Lemma 18, Eq. (29), p. 10: for channels `W_i : X → D(H_B)`, `i = 1, …, r`, a probability
distribution `{γ_i}` and every `ε ∈ [0, 1]`,
`χ*_{max,ε}(Σ_i γ_i W_i) ≤ max_i χ*_{max,ε}(W_i)`. -/
theorem lemma_18 {X b : Type} [Fintype b] [DecidableEq b] {r : ℕ}
    (W : Fin r → X → Matrix b b ℂ) (hW : ∀ i, IsChannel (W i))
    (γ : Fin r → ℝ) (hγ : ∀ i, 0 ≤ γ i) (hγ1 : ∑ i, γ i = 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    chiMaxStar ε (mixChannel γ W) ≤ ⨆ i, chiMaxStar ε (W i) := by sorry

end SmoothEntropyHT
