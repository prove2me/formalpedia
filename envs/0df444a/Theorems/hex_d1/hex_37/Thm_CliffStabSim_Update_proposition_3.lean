-- Prove2me | Theorems.hex_d1.hex_37.Thm_CliffStabSim_Update_proposition_3
-- name    : CliffStabSim.Update.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:51.080482+00:00
-- url     : https://prove2.me/theorems/d1375b4b-9e63-5d8e-be7b-51c45860015e
-- title:
--   Proposition 3 — after any sequence, $[M,G']\in\pm B_{gc}$ for every current generator
-- statement:
--   Assume the standing assumptions of Sec. VI B. After any sequence of Pauli-or-hook errors and protocol measurements, with current state $\psi$ and current generators $G_1',\dots,G_n'$, for every Hermitian protocol measurement $M$ and every current generator $G'$:
--   $$[M,G']\in\pm B_{gc}\qquad\text{(Eq. (111))},$$
--   and $M$ and $G'$ effectively commute or effectively anticommute on the current state:
--   $$[M,G']\,\psi=\pm\psi\qquad\text{(Eq. (112))}.$$
--
--   This is the dichotomy that makes the Clifford-stabilizer group update analogous to the Pauli-stabilizer one.
--
--   Differences from the source:
--   - encoding: 'after any sequence of Pauli-or-hook errors and protocol measurements', 'the current generators/group/state' → a pair (ψ, G') reachable in the inductive execution `Reach F ψ₀` (any finite sequence; any pivot among the effectively anticommuting generators; any outcome of nonzero Born probability; generators unchanged when no generator effectively anticommutes); the current group is `curGroup G'`; reason: the update rules of Sec. VI B written as a transition relation; every sequence and branch of the source is one execution
--   - reading: Pauli-or-hook errors (single-qubit Pauli errors and Clifford errors each equal to a Clifford factor with the same support, p. 14) → a data-error step is `X_q^a Z_q^b` or an element of `L_C`; reason: hook errors are the Clifford factors themselves (p. 14); products of several errors are sequences of steps
--   - generalization: protocol measurement = measurement of a noiseless original generator (Sec. VI B 1) → any Hermitian effectively measured operator of Eq. (127) (factorwise dressings D_i ∈ D, including the (C†)² dressing of Sec. VI B 2); reason: Sec. VI B 2 (p. 18-19) extends the statement to these operators; taking all t_i = 0 gives the noiseless generators, so the source's claim is the special case
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Proposition 3, Eqs. (111)-(112), pp. 17-18; Eqs. (120)-(122), p. 18

import Mathlib
import Definitions.hex_8c.hex_eb.Def_CliffStabSim_Update_Protocol

open Matrix

namespace CliffStabSim.Update

/-- Proposition 3 (arXiv:2609.16929v1, pp. 17-18): after any sequence of Pauli-or-hook errors and
protocol measurements, for any protocol measurement `M` and every current generator `G'`,
`[M, G'] ∈ ±B_gc` (Eq. (111)) and `[M, G'] ψ = ±ψ` on the current state (Eq. (112)). -/
theorem proposition_3 {n : ℕ} (F : FactoredGens n) (ψ₀ : Vec n) (hS : StandingSetting F ψ₀)
    {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G)
    (M : Op n) (hM : M ∈ effMeasured F) (hMh : Mᴴ = M) :
    ∀ j : Fin n, (gcomm M (G j) ∈ Bgc F ∨ -gcomm M (G j) ∈ Bgc F) ∧
      (EffComm M (G j) ψ ∨ EffAnti M (G j) ψ) := by sorry

end CliffStabSim.Update
