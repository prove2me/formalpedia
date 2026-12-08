-- Prove2me | Theorems.hex_65.hex_19.Thm_CloningCopy_theorem_S1
-- name    : CloningCopy.theorem_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:24.370463+00:00
-- url     : https://prove2.me/theorems/651959cf-8a8e-5717-8ffb-a01ce6e88fac
-- title:
--   Theorem S1 — lower bound $N\ge Mrd/(60\varepsilon)$
-- statement:
--   Let $1\le r\le d$ with $d\ge2$ and $0<\varepsilon<1/30$, and let $M,N\ge0$. If a CPTP map $\mathcal T:\mathrm{End}((\mathbb C^d)^{\otimes N})\to\mathrm{End}((\mathbb C^d)^{\otimes(N+M)})$ clones every $d$-dimensional state $\rho$ of rank at most $r$ with fidelity $F(\mathcal T(\rho^{\otimes N}),\rho^{\otimes(N+M)})\ge1-\varepsilon$ (squared Uhlmann fidelity), then
--
--   $$N\ \ge\ \frac{1}{60}\,\frac{Mrd}{\varepsilon}.$$
--
--   Differences from the source:
--   - encoding: N = Ω(Mrd/ε) → N ≥ Mrd/(60ε); reason: the explicit constant of (S60), PDF 14, which the proof derives
--   - encoding: worst-case fidelity inf_ρ F(ρ^{⊗(N+M)}, T(ρ^{⊗N})) ≥ 1 − ε (S30) → MixedCloning.Optimal.Clones: T CPTP and 1 − ε ≤ fidelity (T ρ^{⊗N}) ρ^{⊗(N+M)} for every state ρ of rank ≤ r; reason: inf ≥ 1 − ε iff every element is; the Uhlmann fidelity is symmetric on states, so the argument order is immaterial
--   - generalization: M ≥ 1 additional copies → every M ≥ 0; reason: for M = 0 the conclusion is 0 ≤ N; every M ≥ 1 is the source statement
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Theorem S1, p. 5

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model

noncomputable section

open MixedCloning.Optimal

namespace CloningCopy

/-- Theorem S1 (Supplemental Material, p. 5; PDF 11), lower bound with the constant of (S60): let
`1 ≤ r ≤ d`, `d ≥ 2`, `0 < ε < 1/30`. Every CPTP `N → N + M` cloning map with fidelity at least `1 − ε`
on every `d`-dimensional state of rank at most `r` has `N ≥ Mrd/(60ε)`. -/
theorem theorem_S1 (d r M N : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 30)
    (T : Cloner d N (N + M)) (hT : Clones d r N M ε T) :
    (M : ℝ) * r * d / (60 * ε) ≤ N := by sorry

end CloningCopy
