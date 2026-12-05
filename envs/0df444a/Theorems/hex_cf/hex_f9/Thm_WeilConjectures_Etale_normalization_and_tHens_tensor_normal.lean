-- Prove2me | Theorems.hex_cf.hex_f9.Thm_WeilConjectures_Etale_normalization_and_tHens_tensor_normal
-- name    : WeilConjectures.Etale.normalization_and_tHens_tensor_normal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:03.513186+00:00
-- url     : https://prove2.me/theorems/cff9cc4f-c909-558c-ad68-2c9b14064a14
-- title:
--   Normalization in a finite separable extension of a strictly henselian normal domain
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian integrally closed strictly henselian local domain with fraction field $F$ and $F_2/F$ finite separable. The integral closure $A_2$ of $A$ in $F_2$ is finite over $A$, noetherian, integrally closed, henselian local with separably closed residue field, and $A\{t\}\otimes_AA_2$ is a noetherian integrally closed domain.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.2 and its proof, pp. 59–59 (PDF pp. 64–64). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 161.8 (tag 032L), p. 442. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.4 (tag 04GH), p. 414. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.normalization_and_tHens_tensor_normal (A F F₂ : Type) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [Field F] [Algebra A F] [IsFractionRing A F] [Field F₂]
    [Algebra F F₂] [Algebra A F₂] [IsScalarTower A F F₂] [FiniteDimensional F F₂]
    [Algebra.IsSeparable F F₂] :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    Module.Finite A (integralClosure A F₂) ∧ IsNoetherianRing (integralClosure A F₂) ∧
      IsIntegrallyClosed (integralClosure A F₂) ∧
      ∃ h : HenselianLocalRing (integralClosure A F₂),
        letI := h
        IsSepClosed (ResidueField (integralClosure A F₂)) ∧
        IsDomain (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) ∧
        IsNoetherianRing (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) ∧
        IsIntegrallyClosed (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) := by sorry
