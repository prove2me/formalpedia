-- Prove2me | Theorems.hex_56.hex_00.Thm_ChanTomoPT_theorem_3_3
-- name    : ChanTomoPT.theorem_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:11.462484+00:00
-- url     : https://prove2.me/theorems/5600f670-01ed-5089-af20-63a6a347650c
-- title:
--   Theorem 3.3 — estimation tasks for channels reduce to their dilations
-- statement:
--   Let $d_1,d_2,r$ be positive integers with $rd_2\ge d_1$ and $\{A_{\mathcal E}\}$ an estimation task. If a parallel tester making $n$ queries to an arbitrary dilation $V\in\mathrm{Dilation}^r(\mathcal E)$ of an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ outputs an element of $A_{\mathcal E}$ with probability at least $1-\delta$, then a parallel tester making $n$ queries to $\mathcal E$ itself outputs an element of $A_{\mathcal E}$ with probability at least $1-\delta$.
--
--   Differences from the source:
--   - encoding: outcomes i ∈ A_E of the new tester → outcome type Option ι, accepted outcomes some  A_E; reason: the extra outcome ⊥ of Theorem 3.1 is never accepted
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 3.3, p. 19

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 3.3** (arXiv:2604.17369v2, Theorem 3.3, p. 19). Let `d1, d2, r` be positive integers
with `r d2 ≥ d1` and `{A_E}_{E ∈ QChan^r_{d1,d2}}` an estimation task (Definition 3.2: `A_E` is the
set of outcomes accepted when the channel is `E`). If a parallel tester making `n` queries to an
arbitrary dilation `V ∈ Dilation^r(E)` of an unknown channel `E ∈ QChan^r_{d1,d2}` produces an
outcome in `A_E` with probability at least `1 − δ`, then another parallel tester making `n` queries
to `E` itself produces an outcome in `A_E` with probability at least `1 − δ`.

The new tester's outcome type is `Option ι` (the extra outcome `none` is never accepted). -/
theorem theorem_3_3 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hr : 0 < r)
    (hτ : d1 ≤ r * d2) (n : ℕ) {ι : Type} (A : Superop (Fin d1) (Fin d2) → Set ι) (δ : ℝ)
    (T : ParTester (Fin d1) (Fin d2 × Fin r) n ι)
    (hT : ∀ E ∈ QChan r d1 d2, ∀ V ∈ Dilation r E, 1 - δ ≤ succProb T.T (isoChan V) (A E)) :
    ∃ T' : ParTester (Fin d1) (Fin d2) n (Option ι),
      ∀ E ∈ QChan r d1 d2, 1 - δ ≤ succProb T'.T E (some '' A E) := by sorry

end ChanTomoPT
