-- Prove2me | Theorems.hex_a8.hex_21.Thm_CliffStabSim_Update_uniqueness_preserved
-- name    : CliffStabSim.Update.uniqueness_preserved
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:43.15955+00:00
-- url     : https://prove2.me/theorems/a8210941-cd26-525b-b546-8dfe6d5489c5
-- title:
--   Sec. VI B 1 — the current generators still uniquely stabilize the current state
-- statement:
--   Assume the standing assumptions of Sec. VI B (Hermitian generators $G_1,\dots,G_n$ with fixed factorizations, every dressing $D_C(E_P)$ a Pauli of weight at most one, all of them mutually commuting), let $\psi_0$ be a normalized state stabilized by every $G_j$ whose common $+1$ eigenspace is one-dimensional (so $\psi_0$ is uniquely stabilized), and suppose the original generators satisfy primary-support exactness (Definition 1) for dressing axes $Q$. Then after any sequence of Pauli-or-hook errors and protocol measurements, the current generators $G_1',\dots,G_n'$ uniquely stabilize the current state $\psi$: $\psi\neq0$, $G_j'\psi=\psi$ for all $j$, and every common $+1$ eigenvector of the $G_j'$ is a multiple of $\psi$.
--
--   This is what allows the Clifford-stabilizer group to track the state.
--
--   Differences from the source:
--   - encoding: 'after any sequence of Pauli-or-hook errors and protocol measurements', 'the current generators/group/state' → a pair (ψ, G') reachable in the inductive execution `Reach F ψ₀` (any finite sequence; any pivot among the effectively anticommuting generators; any outcome of nonzero Born probability; generators unchanged when no generator effectively anticommutes); the current group is `curGroup G'`; reason: the update rules of Sec. VI B written as a transition relation; every sequence and branch of the source is one execution
--   - reading: Pauli-or-hook errors (single-qubit Pauli errors and Clifford errors each equal to a Clifford factor with the same support, p. 14) → a data-error step is `X_q^a Z_q^b` or an element of `L_C`; reason: hook errors are the Clifford factors themselves (p. 14); products of several errors are sequences of steps
--   - generalization: protocol measurement = measurement of a noiseless original generator (Sec. VI B 1) → any Hermitian effectively measured operator of Eq. (127) (factorwise dressings D_i ∈ D, including the (C†)² dressing of Sec. VI B 2); reason: Sec. VI B 2 (p. 18-19) extends the statement to these operators; taking all t_i = 0 gives the noiseless generators, so the source's claim is the special case
--   - reading: 'if the original group does so' with 'we here assume that the generators satisfy the property in Definition 1' (and the Sec. VI B assumptions) → hypotheses: the Sec. VI B standing assumptions (`StandingSetting`: Hermitian generators, weight-one commuting dressings, ψ₀ normalized and stabilized), a one-dimensional common +1 eigenspace of the original generators, dressing axes Q and primary-support exactness of the original generators; reason: exactly the assumptions the paragraph names; Hermiticity of each measured operator is required per measurement step by `Reach`
--   - reading: Q_q is 'the Pauli axis of the nontrivial Pauli dressings acting on qubit q' (Eq. (136)); unspecified on qubits no dressing touches → Q is a parameter satisfying `IsDressingAxis F Q`; the statement holds for every such choice for which the remaining hypotheses hold; reason: on touched qubits Q_q is forced; on untouched qubits the source fixes no convention, and the statement is asserted for every choice
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. VI B 1, p. 18

import Mathlib
import Definitions.hex_8c.hex_eb.Def_CliffStabSim_Update_Protocol

open Matrix

namespace CliffStabSim.Update

/-- Sec. VI B 1 (arXiv:2609.16929v1, p. 18): under the Sec. VI B assumptions, if the original
generators uniquely stabilize the initial state (one-dimensional common `+1` eigenspace) and
satisfy primary-support exactness (Definition 1), then after any sequence of Pauli-or-hook errors
and protocol measurements (of Hermitian effectively measured operators) the current generators
still uniquely stabilize the current state. -/
theorem uniqueness_preserved {n : ℕ} (F : FactoredGens n) (Q : Fin n → ZMod 2 × ZMod 2)
    (ψ₀ : Vec n) (hS : StandingSetting F ψ₀) (huniq : Module.finrank ℂ (stabSpace F.gen) = 1)
    (hQ : IsDressingAxis F Q) (hex : PrimarySupportExact Q F.gen)
    {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G) :
    UniquelyStabilizes G ψ := by sorry

end CliffStabSim.Update
