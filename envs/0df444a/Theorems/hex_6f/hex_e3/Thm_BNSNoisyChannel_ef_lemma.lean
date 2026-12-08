-- Prove2me | Theorems.hex_6f.hex_e3.Thm_BNSNoisyChannel_ef_lemma
-- name    : BNSNoisyChannel.ef_lemma
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:08.431478+00:00
-- url     : https://prove2.me/theorems/6fe3e044-df51-5cbc-af36-7c340889453d
-- title:
--   Lemma (entanglement fidelity lemma for operations), Eq. (7.34) — $S(\rho)\le I(\rho,\mathcal E)+2+4(1-F_e(\rho,\mathcal D\circ\mathcal E))\log_2d$
-- statement:
--   Let $\rho$ be a density operator on $\mathbb C^a$, $d=\dim\mathbb C^a$, and $\mathcal E$ a trace-preserving operation from $\mathbb C^a$ to $\mathbb C^b$. Then for every trace-preserving $\mathcal D$ from $\mathbb C^b$ to $\mathbb C^a$,
--   $$S(\rho)\le I(\rho,\mathcal E)+2+4\big(1-F_e(\rho,\mathcal D\circ\mathcal E)\big)\log_2d.$$
--
--   Differences from the source:
--   - encoding: log d → Real.logb 2 (Fintype.card a); reason: the paper's logarithms are base 2 (p. 5; the 'dyadic' h of (6.9)) and d is the dimension of the system of rho (p. 5, remark 3)
--   - generalization: E and D on a d-dimensional Q with Q′ also d-dimensional (convention, p. 3) → E from C^a to an arbitrary finite space C^b and D from C^b back to C^a; reason: the paper states (p. 14) that all its results go through for different input and output spaces; equal spaces are the paper's case, so the statement specializes to it
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Lemma (entanglement fidelity lemma for operations), p. 11

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII C, Lemma (entanglement fidelity lemma for operations), Eq. (7.34), p. 11: for a
density `ρ` on `ℂ^a` (`d = dim = |a|`), a trace-preserving `E` and every trace-preserving `D`,
`S(ρ) ≤ I(ρ, E) + 2 + 4 (1 − F_e(ρ, D ∘ E)) log₂ d`. -/
theorem ef_lemma {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix a a ℂ) (hρ : IsDensity ρ) (E : Op a b) (hE : IsChannel E) (D : Op b a)
    (hD : IsChannel D) :
    entropy ρ ≤ coherentInfo ρ E + 2 +
      4 * (1 - entFidelity ρ (D ∘ E)) * Real.logb 2 (Fintype.card a) := by sorry

end BNSNoisyChannel
