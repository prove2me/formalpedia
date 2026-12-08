-- Prove2me | Theorems.hex_9d.hex_0a.Thm_AmortizedEnt_proposition_9
-- name    : AmortizedEnt.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:26.146103+00:00
-- url     : https://prove2.me/theorems/9d0a93b0-4b42-5b75-844c-7226ea41ad73
-- title:
--   Proposition 9 (Dimension bound) — $E_S^A(\mathcal N)\le\min\{E_S(\Phi_A),E_S(\Phi_B)\}$; $E^A_R,R^A\le\log_2\min\{|A|,|B|\}$
-- statement:
--   Let $\mathcal N_{A\to B}$ be a channel. For every entanglement measure $E_S$ subadditive with respect to states,
--   $$E_S^A(\mathcal N)\le\min\{E_S(A;\bar A)_\Phi,E_S(B;\bar B)_\Phi\},$$
--   with $\Phi$ the maximally entangled state on $A\bar A$ (resp. $B\bar B$), $\bar A\cong A$, $\bar B\cong B$. Moreover
--   $$E^A_R(\mathcal N)\le\log_2\min\{|A|,|B|\},\qquad R^A(\mathcal N)\le\log_2\min\{|A|,|B|\}.$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: an entanglement measure is "any function of a bipartite quantum state" → an EReal-valued function that is finite (≠ ⊤) on states, besides LOCC monotone, zero on product states and non-negative; reason: the paper subtracts its values in (2.1) and treats them as real numbers
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 9, p. 9 (PDF p. 9)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 9 (Dimension bound)** (arXiv:1707.07721v3, p. 9, Eqs. (2.38)–(2.39)). For every
entanglement measure `E_S` subadditive with respect to states and every channel `N_{A→B}`,
`E_S^A(N) ≤ min{E_S(A;Ā)_Φ, E_S(B;B̄)_Φ}` (`Φ` maximally entangled, `Ā ≅ A`, `B̄ ≅ B`); and
`E^A_R(N), R^A(N) ≤ log₂ min{|A|, |B|}`. -/
theorem proposition_9 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    (N : WildeQIT.QChannel A B) :
    (∀ E : BipFun, IsEntanglementMeasure E → IsSubadditive E →
      amortized E N ≤ min (E.val (maxEntangled A)) (E.val (maxEntangled B))) ∧
    amortizedREE N ≤
      ((Real.logb 2 (min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) : EReal) ∧
    amortizedRains N ≤
      ((Real.logb 2 (min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) : EReal) := by sorry

end AmortizedEnt
