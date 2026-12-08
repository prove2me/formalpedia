-- Prove2me | Theorems.hex_74.hex_4b.Thm_AmortizedEnt_proposition_8
-- name    : AmortizedEnt.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:36.624246+00:00
-- url     : https://prove2.me/theorems/744bf5eb-d898-5869-9c6e-5280f47d8283
-- title:
--   Proposition 8 — teleportation-simulable with resource $\omega_{RB}$ $\Rightarrow$ $E_S^A(\mathcal N)\le E_S(R;B)_\omega$
-- statement:
--   Let $E_S$ be an entanglement measure that is subadditive with respect to states. If $\mathcal N_{A\to B}$ is teleportation-simulable with associated resource state $\omega_{RB}$, then
--   $$E_S^A(\mathcal N)\le E_S(R;B)_\omega.$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an entanglement measure is "any function of a bipartite quantum state" → an EReal-valued function that is finite (≠ ⊤) on states, besides LOCC monotone, zero on product states and non-negative; reason: the paper subtracts its values in (2.1) and treats them as real numbers
--   - reading: ω_{RB} with Bob's share written B, and |B| the channel output dimension → Bob's share is a separate finite type Bres; |B| = card B of the channel output; reason: the paper writes B for both systems; Theorem 12 fixes |B| as the channel output dimension
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 8, p. 9 (PDF p. 9)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_37.hex_b4.Def_AmortizedEnt_Simulation

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 8** (arXiv:1707.07721v3, p. 9, Eq. (2.33)). Let `E_S` be an entanglement measure
that is subadditive with respect to states. If `N_{A→B}` is teleportation-simulable with
associated resource state `ω_{RB}` (`Bres` Bob's share), then `E_S^A(N) ≤ E_S(R;B)_ω`. -/
theorem proposition_8 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    {R Bres : Type} [Fintype R] [DecidableEq R] [Fintype Bres] [DecidableEq Bres]
    (E : BipFun) (hE : IsEntanglementMeasure E) (hsub : IsSubadditive E)
    (N : WildeQIT.QChannel A B) (ω : Matrix (R × Bres) (R × Bres) ℂ)
    (h : IsTeleSimulable N ω) :
    amortized E N ≤ E.val ω := by sorry

end AmortizedEnt
