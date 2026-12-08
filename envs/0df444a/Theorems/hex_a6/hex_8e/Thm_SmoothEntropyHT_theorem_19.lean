-- Prove2me | Theorems.hex_a6.hex_8e.Thm_SmoothEntropyHT_theorem_19
-- name    : SmoothEntropyHT.theorem_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:51.180711+00:00
-- url     : https://prove2.me/theorems/a68e4c20-63e8-502e-9f8f-bbb362bac133
-- title:
--   Theorem 19 — two-sided one-shot bounds on the $\varepsilon$-error capacity $C^{(1)}_\varepsilon(W)$
-- statement:
--   For every channel $W:X\to D(H_B)$ ($X$ an arbitrary set, $H_B$ finite-dimensional, $W$ any map into states) and all $0<\varepsilon'<\varepsilon<\varepsilon''<1$, the one-shot $\varepsilon$-error capacity satisfies
--   $$\chi^*_{\max,\sqrt{1-(\varepsilon')^2}}(W)+\log\frac{\varepsilon'(\varepsilon-\varepsilon')^2}{8\varepsilon}\le C^{(1)}_\varepsilon(W)\le\chi^*_{\max,1-\varepsilon''}(W)-\log(\varepsilon''-\varepsilon)\qquad(31),$$
--   with logarithms base 2 and $D^\delta_{\max}$ smoothed over normalized states in the $d_{op}$-ball (Definition 2).
--
--   Differences from the source:
--   - encoding: codes with M in N → codes with 1 ≤ M; reason: M = 0 messages is not a code (p_e would divide by 0)
--   - encoding: the classical register H_X with orthonormal basis {|x>}, x in X → the span of |x> for x in the support of p; reason: the vectors with p(x) = 0 do not enter rho_XB(p), and the divergences do not depend on the embedding
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: C^(1)_eps and chi*_max (empty X gives -inf on both sides) with values in [-inf, +inf] (log 0 = -inf, +inf off support) → C^(1)_eps and chi*_max (empty X gives -inf on both sides) valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Theorem 19, p. 11

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Theorem 19, Eq. (31), p. 11 (the paper's main result): for every channel `W : X → D(H_B)`
(`X` an arbitrary set) and all `0 < ε' < ε < ε'' < 1`, the one-shot `ε`-error capacity satisfies
`χ*_{max,√(1−(ε')²)}(W) + log (ε'(ε − ε')²/(8ε)) ≤ C^{(1)}_ε(W) ≤ χ*_{max,1−ε''}(W) − log (ε'' − ε)`.
-/
theorem theorem_19 {X b : Type} [Fintype b] [DecidableEq b]
    (W : X → Matrix b b ℂ) (hW : IsChannel W)
    (ε' ε ε'' : ℝ) (h0 : 0 < ε') (h1 : ε' < ε) (h2 : ε < ε'') (h3 : ε'' < 1) :
    chiMaxStar (Real.sqrt (1 - ε' ^ 2)) W +
        ((Real.logb 2 (ε' * (ε - ε') ^ 2 / (8 * ε)) : ℝ) : EReal) ≤ oneShotCap ε W ∧
      oneShotCap ε W ≤ chiMaxStar (1 - ε'') W - ((Real.logb 2 (ε'' - ε) : ℝ) : EReal) := by sorry

end SmoothEntropyHT
