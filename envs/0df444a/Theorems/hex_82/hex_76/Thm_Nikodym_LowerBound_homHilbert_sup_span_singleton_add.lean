-- Prove2me | Theorems.hex_82.hex_76.Thm_Nikodym_LowerBound_homHilbert_sup_span_singleton_add
-- name    : Nikodym.LowerBound.homHilbert_sup_span_singleton_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:45.537444+00:00
-- url     : https://prove2.me/theorems/82764075-3e83-5714-b2c7-22800a64dc26
-- title:
--   Lower Bound: hom Hilbert sup span singleton add
-- statement:
--   Blueprint B01: **hypersurface section.** For a homogeneous prime `Q` of `MvPolynomial σ K` and
--   a form `G ∉ Q` of degree `e ≤ t`,
--   `homHilbert (Q ⊔ (G)) t + homHilbert Q (t - e) = homHilbert Q t`. Multiplication by the class of
--   `G` embeds `P_{t-e} ⧸ Q_{t-e}` into `P_t ⧸ Q_t` with image the kernel of the surjection onto
--   `P_t ⧸ (Q ⊔ (G))_t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HypersurfaceDegree.lean#L83-L110
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HypersurfaceDegree.lean#L83-L110

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]

theorem Nikodym.LowerBound.homHilbert_sup_span_singleton_add {Q : Ideal (MvPolynomial σ K)} [Q.IsPrime]
    (hQ : Q.IsHomogeneous (homogeneousSubmodule σ K)) {G : MvPolynomial σ K} {e : ℕ}
    (hG : G.IsHomogeneous e) (hGQ : G ∉ Q) {t : ℕ} (ht : e ≤ t) :
    homHilbert (Q ⊔ Ideal.span {G}) t + homHilbert Q (t - e) = homHilbert Q t := by sorry
