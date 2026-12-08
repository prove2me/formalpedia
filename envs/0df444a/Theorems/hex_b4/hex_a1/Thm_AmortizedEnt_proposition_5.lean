-- Prove2me | Theorems.hex_b4.hex_a1.Thm_AmortizedEnt_proposition_5
-- name    : AmortizedEnt.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:36.384888+00:00
-- url     : https://prove2.me/theorems/b4a1ea77-9e61-5b69-a8cf-2a1b3a40066f
-- title:
--   Proposition 5 (Faithfulness) — entanglement-breaking $\Rightarrow E^A=0$; for faithful $E$, $E^A=0\Rightarrow$ entanglement-breaking
-- statement:
--   Let $E$ be an entanglement measure and $\mathcal N$ a channel. (i) If $E$ is zero on all separable states and $\mathcal N$ is entanglement-breaking, then $E^A(\mathcal N)=0$. (ii) If $E$ is faithful and $E^A(\mathcal N)=0$, then $\mathcal N$ is entanglement-breaking.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an entanglement measure is "any function of a bipartite quantum state" → an EReal-valued function that is finite (≠ ⊤) on states, besides LOCC monotone, zero on product states and non-negative; reason: the paper subtracts its values in (2.1) and treats them as real numbers
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 5, p. 6 (PDF p. 6)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 5 (Faithfulness)** (arXiv:1707.07721v3, p. 6). Let `E` be an entanglement measure.
(i) If `E` is zero on all separable states and `N` is entanglement-breaking, then `E^A(N) = 0`.
(ii) If `E` is faithful and `E^A(N) = 0`, then `N` is entanglement-breaking. -/
theorem proposition_5 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (E : BipFun) (hE : IsEntanglementMeasure E) (N : WildeQIT.QChannel A B) :
    (IsZeroOnSeparable E → IsEntanglementBreaking N → amortized E N = 0) ∧
    (IsFaithful E → amortized E N = 0 → IsEntanglementBreaking N) := by sorry

end AmortizedEnt
