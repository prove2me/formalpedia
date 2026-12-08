-- Prove2me | Theorems.hex_ae.hex_1f.Thm_SmoothEntropyHT_lemma_17
-- name    : SmoothEntropyHT.lemma_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:28.856668+00:00
-- url     : https://prove2.me/theorems/ae1fab00-af47-5106-85ca-23ff1de8d562
-- title:
--   Lemma 17 — $\chi^*_{\max,\varepsilon}(W)\le\chi^*_\alpha(W)+\frac1{\alpha-1}\log\frac2{\varepsilon^2}-\log\sqrt{1-\varepsilon^2}$
-- statement:
--   For every channel $W:X\to D(H_B)$ ($X$ an arbitrary set), every $\varepsilon\in(0,1)$ and every $\alpha\in(1,2]$,
--   $$\chi^*_{\max,\varepsilon}(W)\le\chi^*_\alpha(W)+\frac1{\alpha-1}\log\frac2{\varepsilon^2}-\log\sqrt{1-\varepsilon^2}.$$
--
--   Differences from the source:
--   - encoding: the classical register H_X with orthonormal basis {|x>}, x in X → the span of |x> for x in the support of p; reason: the vectors with p(x) = 0 do not enter rho_XB(p), and the divergences do not depend on the embedding
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: the capacities (sup over P_f(X) of empty X is -inf) with values in [-inf, +inf] (log 0 = -inf, +inf off support) → the capacities (sup over P_f(X) of empty X is -inf) valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Lemma 17, p. 10

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Lemma 17, p. 10: for every channel `W : X → D(H_B)`, `ε ∈ (0, 1)` and `α ∈ (1, 2]`,
`χ*_{max,ε}(W) ≤ χ*_α(W) + (1/(α − 1)) log (2/ε²) − log √(1 − ε²)`. -/
theorem lemma_17 {X b : Type} [Fintype b] [DecidableEq b]
    (W : X → Matrix b b ℂ) (hW : IsChannel W)
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) (α : ℝ) (hα : α ∈ Set.Ioc 1 2) :
    chiMaxStar ε W ≤ chiAlphaStar α W +
      (((1 / (α - 1)) * Real.logb 2 (2 / ε ^ 2) - Real.logb 2 (Real.sqrt (1 - ε ^ 2)) : ℝ) :
        EReal) := by sorry

end SmoothEntropyHT
