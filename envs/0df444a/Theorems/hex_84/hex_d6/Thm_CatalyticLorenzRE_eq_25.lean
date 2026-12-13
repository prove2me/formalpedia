-- Prove2me | Theorems.hex_84.hex_d6.Thm_CatalyticLorenzRE_eq_25
-- name    : CatalyticLorenzRE.eq_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:21.496145+00:00
-- url     : https://prove2.me/theorems/84d61a82-ed85-530b-8b6b-42a1096cbba7
-- title:
--   Eq. (25) — relative majorization ⇒ Lorenz majorization ⇒ catalytic Lorenz majorization; catalytically monotone ⇒ QLD and DPI
-- statement:
--   **Eq. (25).** For finite-dimensional pairs $A,B$ with the support condition: (a) if a quantum channel maps $A$ to $B$ then $A\succ_LB$; (b) $A\succ_LB$ implies $A\succ^*_LB$, and indeed $A\otimes(\tau,\tau)\succ_LB\otimes(\tau,\tau)$ for every full-rank qubit state $\tau$ (an uninformative catalyst); (c) every catalytically Lorenz monotone functional is a QLD and satisfies the data-processing inequality $\mathbb D(\mathcal E(\rho),\mathcal E(\sigma))\le\mathbb D(\rho,\sigma)$.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: quantum channel (CPTP map, possibly between different dimensions) → a finite Kraus family K : Fin r → Matrix B.ι A.ι ℂ with Σ K†K = I; reason: Choi–Kraus: CPTP maps between matrix algebras are exactly the finite Kraus maps
--   - generalization: "choosing an uninformative full-rank qubit catalyst C = (τ, τ)" → for every full-rank qubit state τ, A ⊗ (τ,τ) ≻_L B ⊗ (τ,τ); reason: the paper uses one such τ; every τ works, and the statement specializes to the paper's
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Eq. (25), p. 5

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Eq. (25)** (arXiv:2607.01712v4, Eq. (25), p. 5). `A ≻ B ⟹ A ≻_L B ⟹ A ≻*_L B`; the second
implication with an uninformative full-rank qubit catalyst `(τ, τ)`. Consequently every
catalytically Lorenz monotone functional is a QLD and satisfies the data-processing inequality. -/
theorem eq_25 :
    (∀ A B : Pair, A.IsQ → B.IsQ → RelMaj A B → LorenzGE A B) ∧
    (∀ A B : Pair, A.IsQ → B.IsQ → LorenzGE A B →
      CatLorenzGE A B ∧ ∀ τ : Matrix (Fin 2) (Fin 2) ℂ, IsFullRankQubit τ τ →
        LorenzGE (A.tensor (qubitPair τ τ)) (B.tensor (qubitPair τ τ))) ∧
    (∀ D : Pair → ℝ, IsCatMono D →
      IsQLD D ∧ ∀ A B : Pair, A.IsQ → B.IsQ → RelMaj A B → D B ≤ D A) := by sorry

end CatalyticLorenzRE
