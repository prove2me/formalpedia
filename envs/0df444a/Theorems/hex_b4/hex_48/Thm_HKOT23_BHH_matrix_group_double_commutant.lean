-- Prove2me | Theorems.hex_b4.hex_48.Thm_HKOT23_BHH_matrix_group_double_commutant
-- name    : HKOT23.BHH.matrix_group_double_commutant
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:03.675079+00:00
-- url     : https://prove2.me/theorems/b44859e8-2204-5dd8-922f-d70c27586469
-- title:
--   Finite matrix-group double commutant lies in the representation span
-- statement:
--   Let $G$ be a finite group, $I$ a finite set, and $\sigma:G\to M_I(\mathbb C)$ a multiplicative representation preserving the identity. Suppose $T\in M_I(\mathbb C)$ has the following property: every matrix $S$ that commutes with $\sigma(g)$ for every $g\in G$ also commutes with $T$. Then
--   $$T\in\operatorname{span}_{\mathbb C}\{\sigma(g):g\in G\}.$$
--
--   This finite-dimensional double-commutant statement supplies the algebraic step in the permutation representation form of Schur–Weyl duality.
-- source:
--   Local proved source: [Solutions/HKOT23FiniteGroupDoubleCommutant.lean, lines 60–90](/home/krivi/internship/lean/Solutions/HKOT23FiniteGroupDoubleCommutant.lean:60) (source module Solutions.HKOT23FiniteGroupDoubleCommutant). Local finite-dimensional Schur–Weyl/commutant derivation for BHH16 Lemma 17; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
import Theorems.hex_96.hex_0e.Thm_HKOT23_BHH_finite_group_double_commutant
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Module

theorem HKOT23.BHH.matrix_group_double_commutant {G I : Type*} [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] (σ : G →* Matrix I I ℂ) (T : Matrix I I ℂ)
    (hT : ∀ S : Matrix I I ℂ,(∀ g,Commute (σ g) S) → Commute S T) :
    T ∈ Submodule.span ℂ (Set.range σ) := by sorry
