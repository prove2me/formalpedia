-- Prove2me | Theorems.hex_6f.hex_23.Thm_AmortizedEnt_eq_2_12
-- name    : AmortizedEnt.eq_2_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:34.959883+00:00
-- url     : https://prove2.me/theorems/6f2382f4-1e59-5639-b212-6d23ad8c8509
-- title:
--   Eq. (2.12) — amortized entanglement is at least the channel's entanglement, $E^A(\mathcal N)\ge E(\mathcal N)$
-- statement:
--   For every entanglement measure $E$ and every channel $\mathcal N_{A\to B}$,
--   $$E^A(\mathcal N)\ge E(\mathcal N)=\sup_{\psi_{A'A}}E(A';B)_{\mathcal N(\psi)},$$
--   the supremum over pure states $\psi_{A'A}$ with $A'\cong A$.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an entanglement measure is "any function of a bipartite quantum state" → an EReal-valued function that is finite (≠ ⊤) on states, besides LOCC monotone, zero on product states and non-negative; reason: the paper subtracts its values in (2.1) and treats them as real numbers
--   - encoding: A' isomorphic to A in (2.8) → A' = A (first tensor factor); reason: an isomorphic copy; E is invariant under local relabelings by LOCC monotonicity
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Eq. (2.12) (Section 2.1), p. 5 (PDF p. 5)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Eq. (2.12)** (arXiv:1707.07721v3, Section 2.1, p. 5). The amortized entanglement of a channel
is never smaller than the channel's entanglement: `E^A(N) ≥ E(N)`, for every entanglement
measure `E`. -/
theorem eq_2_12 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (E : BipFun) (hE : IsEntanglementMeasure E) (N : WildeQIT.QChannel A B) :
    channelEnt E N ≤ amortized E N := by sorry

end AmortizedEnt
