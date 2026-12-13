-- Prove2me | Theorems.hex_66.hex_3d.Thm_CatalyticLorenzRE_eq_32
-- name    : CatalyticLorenzRE.eq_32
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:55.535503+00:00
-- url     : https://prove2.me/theorems/663d67de-8d4e-5239-82ce-eff53eb098b2
-- title:
--   Eq. (32) — mixed product formula h_{A⊗X} = h_A ⊙ h_X for classical X
-- statement:
--   **Eq. (32).** For every finite-dimensional pair $A$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, every finite classical pair $X=(p,q)$ and every $\gamma\ge0$: $h_{A\otimes X}(\gamma)=\sum_{x:p_x>0}p_xh_A(\gamma q_x/p_x)$, and the classical product $(h_A\odot h_X)(\gamma)$ of Definition 17 equals $h_{A\otimes X}(\gamma)$.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: h ⊙ k for arbitrary admissible curves "by uniform classical approximation" (Definition 17) → `cprod h k γ` = the common limit of (h_{X_n} ⊙ h_{Y_n})(γ) over all approximating sequences in fixed sectors (`ProdLimit`), 0 if none; reason: the paper's definition; existence and independence of the limit are the conjuncts of `classical_product_props`, not built into the definition
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Eq. (32), p. 6

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Eq. (32)** (arXiv:2607.01712v4, Eq. (32), p. 6; (D.16), p. 20). For every quantum pair `A`
and finite classical pair `X = (p, q)`,
`(h_A ⊙ h_X)(γ) = ∑_{x : pₓ>0} pₓ h_A(γ qₓ/pₓ) = h_{A⊗X}(γ)` for all `γ ⩾ 0`. -/
theorem eq_32 (A : Pair) (hA : A.IsQ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ ∧
      cprod A.hockey X.curve γ = (A.tensor X.toPair).hockey γ := by sorry

end CatalyticLorenzRE
