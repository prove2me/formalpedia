-- Prove2me | Theorems.hex_50.hex_81.Thm_RealQT_proposition_3
-- name    : RealQT.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:13.881867+00:00
-- url     : https://prove2.me/theorems/50817451-f350-55c2-a275-578a54c87217
-- title:
--   Proposition 3 — product vs operational independence in QT and RQT (corrected: $\alpha>0$)
-- statement:
--   Let subsystems be partitioned into blocks.
--
--   1. **QT.** A complex state is operationally independent with respect to the blocks (complex local POVMs) if and only if it is a Kronecker product of block states.
--   2. **RQT.** Every Kronecker product of real block states is operationally independent with respect to real local POVMs.
--   3. **RQT, strictness.** For $0<\alpha\le1$, the real two-qubit matrix $\rho_\alpha=\tfrac14\big(I\otimes I-\alpha\,J\otimes J\big)$ is an RQT state, operationally independent with respect to real local POVMs, and not a Kronecker product of real states.
--
--   So in QT the two readings of independent sources coincide, while in RQT product states are a strictly stronger assumption.
--
--   Differences from the source:
--   - reading: the bipartite case (the multipartite one called straightforward) → any partition of any number of subsystems into blocks; reason: the source asserts the multipartite statement
--   - correction: example $\tfrac14(I\otimes I-\alpha J\otimes J)$ for $0\le\alpha\le1$ → $0<\alpha\le1$; reason: at $\alpha=0$ the state is the product $(I/2)\otimes(I/2)$
--   - reading: 'product-state independence is only sufficient' → sufficiency for all states and the explicit non-product, operationally independent family $\rho_\alpha$; reason: the source proves strictness with this example
--   - encoding: partition into parties → a labelling of the subsystems, not necessarily onto; reason: an unused label is a trivial one-dimensional block and changes neither notion
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 12 (PDF p. 12), Proposition 3, proof pp. 12–13

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition 3** (p. 12). In QT the independent-sources assumption is equivalently product-state
or operational independence; in RQT product-state independence is only sufficient for operational
independence. Precisely: (QT) for subsystems partitioned by `b`, a complex state is operationally
independent (w.r.t. complex local POVMs) iff it is a Kronecker product of block states; (RQT) every
Kronecker product of real block states is operationally independent w.r.t. real local POVMs; and
the real two-qubit state `ρ_α = ¼(I ⊗ I − α J ⊗ J)`, `0 < α ≤ 1`, is a state that is operationally
independent w.r.t. real local POVMs but not a Kronecker product of real states. -/
theorem proposition_3 :
    (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (p : ℕ)
        (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ),
      IsDensity ρ → (IsOpIndep b ρ ↔ IsProductState b ρ)) ∧
    (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (p : ℕ)
        (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℝ),
      IsProductState b ρ → IsOpIndep b ρ) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
        (1 / 4 : ℝ) • (1 - α • piKron (fun _ : Fin 2 => J2))
      IsDensity ρ ∧ IsOpIndep (id : Fin 2 → Fin 2) ρ ∧ ¬ IsProductState (id : Fin 2 → Fin 2) ρ) := by sorry

end RealQT
