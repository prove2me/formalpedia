-- Prove2me | Theorems.hex_8c.hex_13.Thm_ModularQMA_theorem_14
-- name    : ModularQMA.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:59.295708+00:00
-- url     : https://prove2.me/theorems/8c132168-592c-5489-a125-fb895ad04d98
-- title:
--   Theorem 14: VSP for claw states from OSP, for any polynomial m
-- statement:
--   For every polynomial $m$: assuming OSP, there exists VSP (Definition 13) for the claw-state family $\{(|0,x_0\rangle+|1,x_1\rangle)/\sqrt2\}_{x_0,x_1\in\{0,1\}^{m(\lambda)}}$: a PPT sender and QPT receiver whose joint output is $\mathrm{negl}$-close in trace distance to $2^{-2m}\sum_{x_0,x_1}|x_0,x_1\rangle\langle x_0,x_1|\otimes|\psi_{x_0,x_1}\rangle\langle\psi_{x_0,x_1}|$, and simulation security: for every $\varepsilon=1/\mathrm{poly}$, QPT receiver and advice $\rho_{A,E}$ there is a QPT simulator such that every QPT distinguisher has advantage $\le\varepsilon+\mathrm{negl}(\lambda)$.
--
--   Differences from the source:
--   - reading: advantage ≤ ε in the simulation games (Definitions 11, 13, 19) → advantage ≤ ε(λ) + negl(λ), the negligible function per adversary and distinguisher; reason: asymptotic reading; for every ε = 1/poly it is equivalent to ≤ ε for all large λ
--   - reading: ideal experiment: if b = 0, i = ⊥ and |ψ_i⟩ = 0 → the simulator's second stage receives |0…0⟩; reason: a zero vector would erase the aborting branch; the abort branch must be simulated
--   - reading: assuming OSP (Definition 12) → an OSP protocol exists: PPT sender, QPT receiver, correctness as the expected squared norm E‖Π_b|s⟩|ψ⟩‖² = 1 − negl(λ), security against every QPT receiver with a final QPT measurement; reason: for t ∈ [0,1], 1 − t ≤ 1 − t² ≤ 2(1 − t), so the squared and unsquared expectations are equivalent
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Theorem 14, p. 13

import Mathlib
import Definitions.hex_99.hex_f7.Def_ModularQMA_Primitives

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Theorem 14** (p. 13, VSP for claw states). Assuming OSP, there exists VSP (Definition 13) for
the claw-state family `{(|0, x₀⟩ + |1, x₁⟩)/√2}_{x₀,x₁ ∈ {0,1}^{m(λ)}}`, for any polynomial
`m(λ)`. -/
theorem theorem_14 (m : Polynomial ℕ) : OSPExists → VSPExists (clawFamily m.eval) := by sorry

end ModularQMA
