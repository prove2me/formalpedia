-- Prove2me | Theorems.hex_b6.hex_f6.Thm_HarrowThesis_QuantumTypes_eq_6_5
-- name    : HarrowThesis.QuantumTypes.eq_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:47.927965+00:00
-- url     : https://prove2.me/theorems/b6f6d41b-7a7d-585f-a9ab-795882c6b868
-- title:
--   Eq. (6.5): $(n+1)^{-d}\exp(-nD(\bar t\|P))\le P^{\otimes n}(T_t)\le\exp(-nD(\bar t\|P))$
-- statement:
--   For every probability distribution $P$ on $[d]$, every $n\ge1$ and every type $t\in\mathcal T^n_d$,
--   $$(n+1)^{-d}\exp(-nD(\bar t\|P))\le P^{\otimes n}(T_t)\le\exp(-nD(\bar t\|P)),$$
--   where $P^{\otimes n}(T_t)=\sum_{x^n\in T_t}P(x_1)\cdots P(x_n)$, $D$ is the relative entropy in bits ($+\infty$ when $\bar t$ charges a letter of $P$-probability $0$, in which case both bounds are $0$) and $\exp$ is base 2.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit (t̄ = t/n, λ̄ = λ/n) → hypothesis 0 < n; reason: the normalized type/diagram is undefined at n = 0; excludes only that undefined case
--   - encoding: exp(−nD) with D = +∞ when some letter of positive weight has probability 0 → expNegMul n D = 0 when D = ⊤ (EReal-valued D, real or ⊤); reason: Lean convention for exp(−∞) = 0; same value on every instance
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.5), p. 126

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.5), p. 126 (§6.1): for every probability
distribution `P` on `[d]` and every type `t ∈ T^n_d` (`n ≥ 1`),
`(n + 1)^{−d} exp(−nD(t̄‖P)) ≤ P^{⊗n}(T_t) ≤ exp(−nD(t̄‖P))`, with `exp` base 2,
`P^{⊗n}(T_t) = Σ_{xⁿ ∈ T_t} P(x₁)⋯P(xₙ)` and `exp(−n · ∞) = 0`. -/
theorem eq_6_5 {d n : ℕ} (hn : 0 < n) (t : Fin d → ℕ) (ht : IsType d n t)
    (P : Fin d → ℝ) (hP : IsProbVec P) :
    ((n + 1 : ℝ) ^ d)⁻¹ * expNegMul n (relEntropy (typeFrac n t) P) ≤
        iidProb P (typeClass n t) ∧
      iidProb P (typeClass n t) ≤ expNegMul n (relEntropy (typeFrac n t) P) := by sorry

end HarrowThesis.QuantumTypes
