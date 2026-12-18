-- Prove2me | Theorems.hex_51.hex_f4.Thm_CliffStabSim_Update_exactness_current
-- name    : CliffStabSim.Update.exactness_current
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:37.688568+00:00
-- url     : https://prove2.me/theorems/51f4ba37-572f-5a64-9515-d0317fc92bb9
-- title:
--   Note after Definition 1 — primary-support exactness passes to the current generators
-- statement:
--   Assume the standing assumptions of Sec. VI B, let $Q$ be a choice of dressing axes, and suppose the original generators $G_1,\dots,G_n$ satisfy primary-support exactness (Definition 1) with respect to $Q$. Then after any sequence of Pauli-or-hook errors and protocol measurements, the current generators $G_1',\dots,G_n'$ satisfy primary-support exactness with respect to $Q$: they have dressing-anticommutation supports $v_1',\dots,v_n'$ (Eq. (138)), and for every $m\in\mathbb F_2^n$
--   $$\sum_jm_jv_j'=0\iff\prod_{j=1}^nG_j'^{\,m_j}=i^uQ(c)\ \text{ for some }u,c .$$
--
--   This lets Propositions 4 and 5, stated for the current generators, be applied throughout the protocol.
--
--   Differences from the source:
--   - encoding: 'after any sequence of Pauli-or-hook errors and protocol measurements', 'the current generators/group/state' → a pair (ψ, G') reachable in the inductive execution `Reach F ψ₀` (any finite sequence; any pivot among the effectively anticommuting generators; any outcome of nonzero Born probability; generators unchanged when no generator effectively anticommutes); the current group is `curGroup G'`; reason: the update rules of Sec. VI B written as a transition relation; every sequence and branch of the source is one execution
--   - reading: Pauli-or-hook errors (single-qubit Pauli errors and Clifford errors each equal to a Clifford factor with the same support, p. 14) → a data-error step is `X_q^a Z_q^b` or an element of `L_C`; reason: hook errors are the Clifford factors themselves (p. 14); products of several errors are sequences of steps
--   - generalization: protocol measurement = measurement of a noiseless original generator (Sec. VI B 1) → any Hermitian effectively measured operator of Eq. (127) (factorwise dressings D_i ∈ D, including the (C†)² dressing of Sec. VI B 2); reason: Sec. VI B 2 (p. 18-19) extends the statement to these operators; taking all t_i = 0 gives the noiseless generators, so the source's claim is the special case
--   - reading: 'does not have a primary part' / 'zero-primary' (informal, p. 20) → the product equals i^u Q(c) for some u ∈ ℕ and c ∈ F₂^n (`Bzp`, `PrimarySupportExact`); reason: Definition 1's own 'Equivalently, the product is a Pauli operator in B' together with Eq. (143) (a product with no primary part has the form i^u Q(c))
--   - reading: Q_q is 'the Pauli axis of the nontrivial Pauli dressings acting on qubit q' (Eq. (136)); unspecified on qubits no dressing touches → Q is a parameter satisfying `IsDressingAxis F Q`; the statement holds for every such choice for which the remaining hypotheses hold; reason: on touched qubits Q_q is forced; on untouched qubits the source fixes no convention, and the statement is asserted for every choice
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, note after Definition 1, p. 20

import Mathlib
import Definitions.hex_8c.hex_eb.Def_CliffStabSim_Update_Protocol

open Matrix

namespace CliffStabSim.Update

/-- Note after Definition 1 (arXiv:2609.16929v1, p. 20): if the original generators satisfy
primary-support exactness, so do the current generators after any sequence of Pauli-or-hook
errors and protocol measurements. -/
theorem exactness_current {n : ℕ} (F : FactoredGens n) (Q : Fin n → ZMod 2 × ZMod 2)
    (ψ₀ : Vec n) (hS : StandingSetting F ψ₀) (hQ : IsDressingAxis F Q)
    (hex : PrimarySupportExact Q F.gen)
    {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G) :
    PrimarySupportExact Q G := by sorry

end CliffStabSim.Update
