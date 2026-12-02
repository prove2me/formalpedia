-- Prove2me | Theorems.hex_97.hex_36.Thm_HKOT23_BHH_martingale_local_bound
-- name    : HKOT23.BHH.martingale_local_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:56.818794+00:00
-- url     : https://prove2.me/theorems/97366328-4f6a-52b7-bb2e-b3ea4032bbd0
-- title:
--   Local martingale estimate with a mixing window
-- statement:
--   Let $I$ be finite, let $E$ be a complex Hilbert space, and write $x=\sum_{j\in I}z_j$ with pairwise orthogonal $z_j\in E$. Let $Q_i$ be self-adjoint continuous operators, let $W_i\subseteq I$ be finite windows, and let $\varepsilon\in\mathbb R$. Assume $\|Q_iz_i\|\le\varepsilon\|z_i\|$ and
--   $$\langle x,Q_iz_i\rangle=\left\langle\sum_{j\in W_i}z_j,Q_iz_i\right\rangle$$
--   for every $i$. Then
--   $$\|z_i\|^2\le\left(\|(I-Q_i)x\|+\varepsilon\left\|\sum_{j\in W_i}z_j\right\|\right)\|z_i\|.$$
--
--   This is the local Hilbert-space estimate that feeds the scalar martingale bound.
-- source:
--   Local Lean source: `Solutions/HKOT23NachtergaeleMartingale.lean`, lines 29–68 (module `Solutions.HKOT23NachtergaeleMartingale`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.martingale_local_bound {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (z : I → E) (x : E) (hx : x=∑ j,z j)
    (horth : ∀ i j,i ≠ j → inner ℂ (z i) (z j)=0)
    (Q : I → E →L[ℂ] E) (hQ : ∀ i,IsSelfAdjoint (Q i))
    (window : I → Finset I) (eps : ℝ)
    (hmix : ∀ i,‖Q i (z i)‖ ≤ eps*‖z i‖)
    (hloc : ∀ i,inner ℂ x (Q i (z i))=
      inner ℂ (∑ j ∈ window i,z j) (Q i (z i))) (i : I) :
    ‖z i‖^2 ≤ (‖(1-Q i) x‖+eps*‖∑ j ∈ window i,z j‖)*‖z i‖ := by sorry
