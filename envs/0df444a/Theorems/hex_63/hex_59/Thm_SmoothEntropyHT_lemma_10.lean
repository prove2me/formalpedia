-- Prove2me | Theorems.hex_63.hex_59.Thm_SmoothEntropyHT_lemma_10
-- name    : SmoothEntropyHT.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:56.973098+00:00
-- url     : https://prove2.me/theorems/6359a17a-a021-56c9-818e-49f0af0ffdc8
-- title:
--   Lemma 10 — $D^\varepsilon_{\max}\le D_\alpha+\frac1{\alpha-1}\log\frac2{\varepsilon^2}-\log\sqrt{1-\varepsilon^2}$
-- statement:
--   Let $\rho$ be a state, $\sigma\ge0$, $\varepsilon\in(0,1)$ and $\alpha\in(1,2]$. Then
--   $$D^\varepsilon_{\max}(\rho\|\sigma)\le D_\alpha(\rho\|\sigma)+\frac1{\alpha-1}\log\frac2{\varepsilon^2}-\log\sqrt{1-\varepsilon^2}\qquad(11).$$
--
--   Differences from the source:
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: D^eps_max and D_alpha with values in [-inf, +inf] (log 0 = -inf, +inf off support) → D^eps_max and D_alpha valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Lemma 10, p. 6

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Lemma 10, Eq. (11), p. 6: for a state `ρ`, `σ ≥ 0`, `ε ∈ (0, 1)` and `α ∈ (1, 2]`,
`D^ε_max(ρ‖σ) ≤ D_α(ρ‖σ) + (1/(α − 1)) log (2/ε²) − log √(1 − ε²)`. -/
theorem lemma_10 {d : Type} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) (hρ : IsDensity ρ) (hσ : σ.PosSemidef)
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) (α : ℝ) (hα : α ∈ Set.Ioc 1 2) :
    Dsmooth ε ρ σ ≤ renyiRelEnt α ρ σ +
      (((1 / (α - 1)) * Real.logb 2 (2 / ε ^ 2) - Real.logb 2 (Real.sqrt (1 - ε ^ 2)) : ℝ) :
        EReal) := by sorry

end SmoothEntropyHT
