-- Prove2me | Theorems.hex_71.hex_0c.Thm_BrickworkPorterThomas_Convergence_marginalMass_eq_circuit
-- name    : BrickworkPorterThomas.Convergence.marginalMass_eq_circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:11.59633+00:00
-- url     : https://prove2.me/theorems/710cefcb-a0e3-5322-80e4-e3afaacfeaac
-- title:
--   Marginal masses of the remaining circuit equal those of the full circuit
-- statement:
--   Let $U=G_*C$ be a depth-$(l+1)$ brickwork circuit on $n=2M$ qubits, where $G_*$ is the gate at position $p$ of the final layer and $C$ is the circuit with $G_*$ replaced by the identity. Let $S$ be a set of qubits containing the output pair $S_*$ of $G_*$ and $x$ a string on the complement of $S$. Then
--
--   $$
--   R_S=\sum_{z\in\{0,1\}^S}|\langle z,x_{\bar S}|C|0^n\rangle|^2=\sum_{y:\ y_{\bar S}=x_{\bar S}}|\langle y|U|0^n\rangle|^2 .
--   $$
--
--   This is the observation behind Eq. (129) of the source: $G_*$ acts inside $S$, so it commutes with the projector $\Pi_S$ onto strings agreeing with $x$ outside $S$ and does not change the mass.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Eqs. (118) and (129), pp. 18–19

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem marginalMass_eq_circuit (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M)))
    (x : Bits (2 * M)) (hS : finalPair M l p ⊆ S) (g : Gates M (l + 1)) :
    marginalMass p S x g =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖circuitMat M (l + 1) g y (zeroBits (2 * M))‖ ^ 2 := by sorry

end BrickworkPorterThomas.Convergence
