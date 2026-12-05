-- Prove2me | Theorems.hex_a2.hex_53.Thm_WeilConjectures_Etale_adjoin_uniformizer_root_isDiscreteValuationRing
-- name    : WeilConjectures.Etale.adjoin_uniformizer_root_isDiscreteValuationRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:28.985993+00:00
-- url     : https://prove2.me/theorems/a253009a-ac21-5b5f-b982-15ece2947fa7
-- title:
--   Adjoining an n-th root of a uniformizer gives a discrete valuation ring
-- statement:
--   Let $A$ be a discrete valuation ring with uniformizer $\pi$, $L$ a field containing $A$, $n\neq0$ and $\theta\in L$ with $\theta^n=\pi$. Then $A[\theta]\subseteq L$ is a discrete valuation ring with uniformizer $\theta$, and $\mathfrak m_AA[\theta]=\mathfrak m_{A[\theta]}^n$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.2 (tag 09EV), p. 343. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u v

theorem WeilConjectures.Etale.adjoin_uniformizer_root_isDiscreteValuationRing
    (A : Type u) (L : Type v) [instRingA : CommRing A] [instDomainA : IsDomain A]
    [instDvrA : IsDiscreteValuationRing A] [instFieldL : Field L] [instAlgebraAL : Algebra A L]
    [instFaithful : FaithfulSMul A L]
    (π : A) (hπ : Irreducible π) (n : ℕ) (hn : n ≠ 0)
    (θ : L) (hθ : θ ^ n = algebraMap A L π) :
    let B := Algebra.adjoin A ({θ} : Set L)
    let t : B := ⟨θ, Algebra.subset_adjoin (Set.mem_singleton θ)⟩
    ∃ h : IsDiscreteValuationRing B,
      letI valuationB : IsDiscreteValuationRing B := h
      Irreducible t ∧
      (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
        (IsLocalRing.maximalIdeal B) ^ n := by sorry
