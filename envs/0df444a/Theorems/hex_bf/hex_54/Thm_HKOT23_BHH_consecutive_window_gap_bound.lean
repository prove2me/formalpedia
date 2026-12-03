-- Prove2me | Theorems.hex_bf.hex_54.Thm_HKOT23_BHH_consecutive_window_gap_bound
-- name    : HKOT23.BHH.consecutive_window_gap_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:40.551748+00:00
-- url     : https://prove2.me/theorems/bf54e34c-960d-5f72-9a21-a80363f1d028
-- title:
--   A consecutive-window martingale spectral-gap criterion
-- statement:
--   Let $E$ be a complex Hilbert space and $G_n$ bounded self-adjoint operators with $G_0=I$ and $G_iG_j=G_jG_i=G_j$ for $i\le j$. Set $D_i=G_i-G_{i+1}$. Fix $N\in\mathbb N$, a positive integer width $w$, and $x\in\ker G_N$. Let $Q_i$ be bounded self-adjoint operators for $i<N$. Suppose $\varepsilon,\gamma\ge0$, $a>0$, $\varepsilon\sqrt w\le1$, $\|Q_iD_ix\|\le\varepsilon\|D_ix\|$, and $D_jQ_i=Q_iD_j$ whenever $j\notin W_i=\{j<N:j\le i<j+w\}$. If real numbers $e_i,E_0$ satisfy $\gamma\|(I-Q_i)x\|^2\le e_i$ and $\sum_i e_i\le aE_0$, then
--   $$\frac\gamma a(1-\varepsilon\sqrt w)^2\|x\|^2\le E_0.$$
--
--   This is the abstract energy estimate that turns local mixing and local gaps into a global gap.
-- source:
--   Local proved source: [Solutions/HKOT23NachtergaeleGapCriterion.lean, lines 7–41](/home/krivi/internship/lean/Solutions/HKOT23NachtergaeleGapCriterion.lean:7) (source module Solutions.HKOT23NachtergaeleGapCriterion). Local consecutive-window form of the Nachtergaele martingale gap criterion used by BHH16; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Mathlib
import Theorems.hex_61.hex_39.Thm_HKOT23_BHH_backwardWindow_overlap
import Theorems.hex_6f.hex_f9.Thm_HKOT23_BHH_bounded_window_sum
import Theorems.hex_d7.hex_19.Thm_HKOT23_BHH_groundSpaceDifference_decomposition
import Theorems.hex_c1.hex_0f.Thm_HKOT23_BHH_groundSpaceDifference_mul_zero
import Theorems.hex_97.hex_36.Thm_HKOT23_BHH_martingale_local_bound
import Theorems.hex_c0.hex_ef.Thm_HKOT23_BHH_martingale_localization_of_commutation
import Theorems.hex_54.hex_df.Thm_HKOT23_BHH_martingale_scalar_bound
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.consecutive_window_gap_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : ℕ → E →L[ℂ] E) (hG : ∀ n,IsSelfAdjoint (G n)) (hzero : G 0=1)
    (hnest : ∀ i j,i ≤ j → G i*G j=G j ∧ G j*G i=G j)
    (N width : ℕ) (hw : 0 < width) (x : E) (hx : G N x=0)
    (Q : Fin N → E →L[ℂ] E) (hQ : ∀ i,IsSelfAdjoint (Q i))
    (eps gamma overlap energy : ℝ) (heps : 0 ≤ eps) (hgamma : 0 ≤ gamma)
    (hoverlap : 0 < overlap) (hsmall : eps*Real.sqrt width ≤ 1)
    (hmix : ∀ i,‖Q i (HKOT23.BHH.groundSpaceDifference G i x)‖ ≤
      eps*‖HKOT23.BHH.groundSpaceDifference G i x‖)
    (hcomm : ∀ i j,j ∉ HKOT23.BHH.backwardWindow N width i → HKOT23.BHH.groundSpaceDifference G j*Q i=
      Q i*HKOT23.BHH.groundSpaceDifference G j)
    (localEnergy : Fin N → ℝ)
    (hlocalEnergy : ∀ i,gamma*‖(1-Q i) x‖^2 ≤ localEnergy i)
    (henergy : (∑ i,localEnergy i) ≤ overlap*energy) :
    gamma/overlap*(1-eps*Real.sqrt width)^2*‖x‖^2 ≤ energy := by sorry
