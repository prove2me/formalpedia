-- Prove2me | Theorems.hex_56.hex_ee.Thm_AmortizedEnt_proposition_7
-- name    : AmortizedEnt.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:12.863735+00:00
-- url     : https://prove2.me/theorems/56eebda3-f490-550d-885a-63d215a05f41
-- title:
--   Proposition 7 (Additivity) — $E^A(\mathcal N\otimes\mathcal M)=E^A(\mathcal N)+E^A(\mathcal M)$ for $E$ additive on states
-- statement:
--   For every entanglement measure $E$ that is additive with respect to states and channels $\mathcal N$, $\mathcal M$,
--   $$E^A(\mathcal N\otimes\mathcal M)=E^A(\mathcal N)+E^A(\mathcal M).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an entanglement measure is "any function of a bipartite quantum state" → an EReal-valued function that is finite (≠ ⊤) on states, besides LOCC monotone, zero on product states and non-negative; reason: the paper subtracts its values in (2.1) and treats them as real numbers
--   - reading: "For any entanglement measurement E that is additive" → every entanglement measure E that is additive with respect to states; reason: "measurement" is a typo for "measure"
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 7, p. 8 (PDF p. 8)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_f0.hex_7e.Def_WildeQIT_Degradable_tensorChannel

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 7 (Additivity)** (arXiv:1707.07721v3, p. 8, Eq. (2.28)). For every entanglement
measure `E` additive with respect to states and channels `N`, `M`:
`E^A(N ⊗ M) = E^A(N) + E^A(M)`. -/
theorem proposition_7 {A₁ B₁ A₂ B₂ : Type} [Fintype A₁] [DecidableEq A₁] [Nonempty A₁] [Fintype B₁]
    [DecidableEq B₁] [Nonempty B₁] [Fintype A₂] [DecidableEq A₂] [Nonempty A₂] [Fintype B₂]
    [DecidableEq B₂] [Nonempty B₂]
    (E : BipFun) (hE : IsEntanglementMeasure E) (hadd : IsAdditive E)
    (N : WildeQIT.QChannel A₁ B₁) (M : WildeQIT.QChannel A₂ B₂) :
    amortized E (WildeQIT.Degradable.tensorChannel N M) = amortized E N + amortized E M := by sorry

end AmortizedEnt
