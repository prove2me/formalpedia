-- Prove2me | Theorems.hex_5c.hex_f2.Thm_AmortizedEnt_proposition_6
-- name    : AmortizedEnt.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:45.762964+00:00
-- url     : https://prove2.me/theorems/5cf2948f-e92c-5efd-9d33-fd6e0459f276
-- title:
--   Proposition 6 (Subadditivity) — $E^A(\mathcal N\otimes\mathcal M)\le E^A(\mathcal N)+E^A(\mathcal M)$
-- statement:
--   For every entanglement measure $E$ and channels $\mathcal N_{A_1\to B_1}$, $\mathcal M_{A_2\to B_2}$,
--   $$E^A(\mathcal N\otimes\mathcal M)\le E^A(\mathcal N)+E^A(\mathcal M).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an entanglement measure is "any function of a bipartite quantum state" → an EReal-valued function that is finite (≠ ⊤) on states, besides LOCC monotone, zero on product states and non-negative; reason: the paper subtracts its values in (2.1) and treats them as real numbers
--   - reading: "For any entanglement measurement E" → every entanglement measure E; reason: "measurement" is a typo for "measure" (the proof uses only the entanglement-measure axioms)
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 6, p. 7 (PDF p. 7)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_f0.hex_7e.Def_WildeQIT_Degradable_tensorChannel

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 6 (Subadditivity)** (arXiv:1707.07721v3, p. 7, Eq. (2.22)). For every
entanglement measure `E` and channels `N_{A₁→B₁}`, `M_{A₂→B₂}`:
`E^A(N ⊗ M) ≤ E^A(N) + E^A(M)` (`N ⊗ M` the published tensor-product channel, Kraus operators
`K_i ⊗ L_j`). -/
theorem proposition_6 {A₁ B₁ A₂ B₂ : Type} [Fintype A₁] [DecidableEq A₁] [Nonempty A₁] [Fintype B₁]
    [DecidableEq B₁] [Nonempty B₁] [Fintype A₂] [DecidableEq A₂] [Nonempty A₂] [Fintype B₂]
    [DecidableEq B₂] [Nonempty B₂]
    (E : BipFun) (hE : IsEntanglementMeasure E) (N : WildeQIT.QChannel A₁ B₁)
    (M : WildeQIT.QChannel A₂ B₂) :
    amortized E (WildeQIT.Degradable.tensorChannel N M) ≤ amortized E N + amortized E M := by sorry

end AmortizedEnt
