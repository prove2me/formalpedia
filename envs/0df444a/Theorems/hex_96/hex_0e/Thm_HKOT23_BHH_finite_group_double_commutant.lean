-- Prove2me | Theorems.hex_96.hex_0e.Thm_HKOT23_BHH_finite_group_double_commutant
-- name    : HKOT23.BHH.finite_group_double_commutant
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:33.618238+00:00
-- url     : https://prove2.me/theorems/960ec84b-51a7-561a-87de-57b6e3000ef7
-- title:
--   Finite-group double commutant lies in the representation span
-- statement:
--   Let $G$ be a finite group, let $V$ be a complex vector space with a specified finite basis, and let $\rho:G\to\operatorname{End}_{\mathbb C}(V)$ be a representation. Suppose $T\in\operatorname{End}_{\mathbb C}(V)$ commutes with every $S$ that commutes with all $\rho(g)$. Then
--   $$T\in\operatorname{span}_{\mathbb C}\{\rho(g):g\in G\}.$$
--
--   This finite-dimensional double-commutant statement underpins the permutation representation form of Schur–Weyl duality.
-- source:
--   Local Lean source: `Solutions/HKOT23FiniteGroupDoubleCommutant.lean`, lines 21–58 (module `Solutions.HKOT23FiniteGroupDoubleCommutant`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Module

theorem HKOT23.BHH.finite_group_double_commutant {G V I : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [Fintype I]
    (ρ : Representation ℂ G V) (b : Basis I ℂ V) (T : Module.End ℂ V)
    (hT : ∀ S : Module.End ℂ V,(∀ g,Commute (ρ g) S) → Commute S T) :
    T ∈ Submodule.span ℂ (Set.range ρ) := by sorry
