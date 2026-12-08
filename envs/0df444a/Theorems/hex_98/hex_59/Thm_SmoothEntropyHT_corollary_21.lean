-- Prove2me | Theorems.hex_98.hex_59.Thm_SmoothEntropyHT_corollary_21
-- name    : SmoothEntropyHT.corollary_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:30.724312+00:00
-- url     : https://prove2.me/theorems/9859032e-34e0-5d0c-91a9-fe920ccd66f5
-- title:
--   Corollary 21 — the one-shot capacity of a mixture of channels
-- statement:
--   Let $W_i:X\to D(H_B)$, $i=1,\dots,r$, be channels and $\{\gamma_i\}_{i=1}^r$ a probability distribution. For every $0<\varepsilon<\varepsilon''<1$ and every $\alpha\in(1,2]$,
--   $$C^{(1)}_\varepsilon\Big(\sum_i\gamma_iW_i\Big)\le\max_i\chi^*_\alpha(W_i)+\frac1{\alpha-1}\log\frac2{(1-\varepsilon'')^2}-\log(\varepsilon''-\varepsilon).$$
--   Stated exactly as printed (stronger than the derivation from (31), Lemmas 17 and 18; see the moderation notes).
--
--   Differences from the source:
--   - encoding: max_i over i = 1..r → iSup over Fin r in EReal; reason: finite nonempty index set (the weights sum to 1)
--   - encoding: codes with M in N → codes with 1 ≤ M; reason: M = 0 messages is not a code (p_e would divide by 0)
--   - encoding: C^(1)_eps and chi*_alpha with values in [-inf, +inf] (log 0 = -inf, +inf off support) → C^(1)_eps and chi*_alpha valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Corollary 21, p. 11

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Corollary 21, p. 11: for channels `W_i : X → D(H_B)`, `i = 1, …, r`, a probability
distribution `{γ_i}`, every `0 < ε < ε'' < 1` and every `α ∈ (1, 2]`,
`C^{(1)}_ε(Σ_i γ_i W_i) ≤ max_i χ*_α(W_i) + (1/(α − 1)) log (2/(1 − ε'')²) − log (ε'' − ε)`. -/
theorem corollary_21 {X b : Type} [Fintype b] [DecidableEq b] {r : ℕ}
    (W : Fin r → X → Matrix b b ℂ) (hW : ∀ i, IsChannel (W i))
    (γ : Fin r → ℝ) (hγ : ∀ i, 0 ≤ γ i) (hγ1 : ∑ i, γ i = 1)
    (ε ε'' : ℝ) (h0 : 0 < ε) (h1 : ε < ε'') (h2 : ε'' < 1) (α : ℝ) (hα : α ∈ Set.Ioc 1 2) :
    oneShotCap ε (mixChannel γ W) ≤ (⨆ i, chiAlphaStar α (W i)) +
      (((1 / (α - 1)) * Real.logb 2 (2 / (1 - ε'') ^ 2) - Real.logb 2 (ε'' - ε) : ℝ) :
        EReal) := by sorry

end SmoothEntropyHT
