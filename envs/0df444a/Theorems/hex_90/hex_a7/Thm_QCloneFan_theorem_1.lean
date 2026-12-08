-- Prove2me | Theorems.hex_90.hex_a7.Thm_QCloneFan_theorem_1
-- name    : QCloneFan.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:24.817236+00:00
-- url     : https://prove2.me/theorems/90a78eca-f060-59eb-bd10-b79341eb823b
-- title:
--   Theorem 1 — a set of states is broadcastable iff the states commute pairwise
-- statement:
--   A family `{σ_i}` of density matrices on a finite-dimensional space `H = ℂ^n` (`n` nonempty, the index set `ι` arbitrary) is broadcastable — some blank state `τ` and some quantum operation `E` on `AB` give `Tr_a E(σ_k ⊗ τ) = Tr_b E(σ_k ⊗ τ) = σ_k` for every `k` — if and only if the `σ_i` commute pairwise.
--
--   Differences from the source:
--   - encoding: quantum operation (finite dimension, ancilla allowed, traced out at the end) → QAlgorithms.IsChannel (a finite normalized Kraus family); reason: Stinespring/Kraus: in finite dimension the CPTP maps are exactly the Kraus families, and an ancilla traced out yields such a map
--   - encoding: states on a finite-dimensional H → density matrices on ℂ^n, n a nonempty finite type, any index set ι; reason: standing assumption of p. 6; a Hilbert space is nonzero
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Theorem 1, p. 9

import Mathlib
import Definitions.hex_9e.hex_cc.Def_QCloneFan_Broadcast

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Theorem 1** (arXiv:1301.2956v4, Sec. II.B, p. 9; Barnum et al.). A family `{σ_i}` of density
matrices on a finite-dimensional space `H = ℂ^n` (`n` nonempty, the index set `ι` arbitrary) is
broadcastable — some blank state `τ` and some quantum operation `E` on `AB` give
`Tr_a E(σ_k ⊗ τ) = Tr_b E(σ_k ⊗ τ) = σ_k` for every `k` — if and only if the `σ_i` commute
pairwise. -/
theorem theorem_1 {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ι : Type*}
    (σ : ι → Matrix n n ℂ) (hσ : ∀ i, QAlgorithms.IsDensityMatrix (σ i)) :
    IsBroadcastable σ ↔ ∀ i j, σ i * σ j = σ j * σ i := by sorry

end QCloneFan
