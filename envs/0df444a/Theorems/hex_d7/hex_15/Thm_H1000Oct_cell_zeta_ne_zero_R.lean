-- Prove2me | Theorems.hex_d7.hex_15.Thm_H1000Oct_cell_zeta_ne_zero_R
-- name    : H1000Oct.cell_zeta_ne_zero_R
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T08:20:30.446988+00:00
-- url     : https://prove2.me/theorems/d715a041-ed51-4c20-84a7-e9aa01815fe1
-- title:
--   Zero-free cell using a larger error radius
-- statement:
--   Let $c,o$ be configurations with center $s_c=\sigma_c+it_c$ given by
--   $\sigma_c=(o.a-o.b)/o.q$, $t_c=c.t_n/2^{c.t_q}$. Let $K\ge1$, $N\ge2$, and
--   let states $x_1,x_2$ satisfy the defined off-line invariants after $N-1$ and
--   $N$ terms. Suppose $\operatorname{checkCell}$ succeeds for radius $r=r_n/r_d$,
--   budget $F=F_n/F_d$, and order $p$. Let $R,L,a,U,B,Q\in\mathbb R$ and
--   $r_0\in\mathbb N$ satisfy
--   $$r\le R,\quad x_2.\mathrm{lhi}\le2^{c.P}L,\quad RL\le1,\quad 0<a\le t_c,\quad
--   \sigma_c\ge0,\quad U\ge0,\quad (\sigma_c+2K-1)^2+t_c^2\le U^2,$$
--   $$Q\ge0,\quad \operatorname{pochNormSq}(1,B,2K+1)\le Q^2,\quad
--   r_0>0,\quad r_0^2\le N,$$
--   and, using the defined $C_p$, $\operatorname{emcB}$, $\operatorname{corrVar}$,
--   and $C_K$,
--   $$C_p(RL)^{p+1}(N-1+\operatorname{emcB}(K,N,a,U))
--   +3\operatorname{corrVar}(K,N,R,a,U)
--   +\frac{C_KQ}{N^{2K}r_0(2K+1/2)}\le F.$$
--   Then $\zeta(s)\ne0$ whenever $|s-s_c|\le r$, $a\le\operatorname{Im}s\le B$,
--   and $1/2\le\operatorname{Re}s\le1$. Real division is totalized as in Lean.
-- source:
--   https://github.com/DrMurphyIsIn/Arda/blob/af4fde8972eb6d4e78c7d9a95933b18b81adf52d/telperion/examples/zeta_reflection/lean/H1000Octant.lean#L879-L913

import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_45.hex_81.Def_ArdaRH65K_Turing121_ArctanTaylor
import Definitions.hex_43.hex_d5.Def_ArdaRH65K_Turing121_ArgHoriz
import Definitions.hex_6b.hex_7b.Def_ArdaRH65K_Turing121_DiffractionCore
import Definitions.hex_13.hex_8e.Def_ArdaRH65K_Turing121_DlvpTheta
import Definitions.hex_0b.hex_d7.Def_ArdaRH65K_Turing121_DlvpZetaRateEffective
import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh
import Definitions.hex_a7.hex_2c.Def_ArdaRH65K_Turing121_EMZetaHighCheck
import Definitions.hex_30.hex_c6.Def_ArdaRH65K_Turing121_EMZetaOfflineCheck
import Definitions.hex_48.hex_41.Def_ArdaRH65K_Turing121_EMZetaOfflineCore
import Definitions.hex_3e.hex_28.Def_ArdaRH65K_Turing121_EMZetaOfflineEval
import Definitions.hex_d7.hex_f2.Def_ArdaRH65K_Turing121_EMZetaOfflineSlab
import Definitions.hex_20.hex_cf.Def_ArdaRH65K_Turing121_EMZetaOfflineSlabCheck
import Definitions.hex_dc.hex_2b.Def_ArdaRH65K_Turing121_EMZetaOfflineSlabClear
import Definitions.hex_7a.hex_58.Def_ArdaRH65K_Turing121_EMZetaOfflineSound
import Definitions.hex_b8.hex_ef.Def_ArdaRH65K_Turing121_EMZetaTail
import Definitions.hex_61.hex_33.Def_ArdaRH65K_Turing121_EdgeClearGlue
import Definitions.hex_dd.hex_36.Def_ArdaRH65K_Turing121_H1000Octant
import Definitions.hex_bf.hex_16.Def_ArdaRH65K_Turing121_Probes_ArbEconomics_Zeta
import Definitions.hex_e7.hex_43.Def_ArdaRH65K_Turing121_RHInBoxAnalytic
import Definitions.hex_b4.hex_31.Def_ArdaRH65K_Turing121_StripRepr
import Definitions.hex_17.hex_2a.Def_ArdaRH65K_Turing121_StripReprR1
import Definitions.hex_04.hex_96.Def_ArdaRH65K_Turing121_TuringBand
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Mathlib
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.IntervalCases
import Theorems.hex_70.hex_07.Thm_ArbEcon_Off_cell_zeta_ne_zero
import Theorems.hex_c9.hex_e5.Thm_H1000Oct_corrVar_mono
namespace ArbEcon
end ArbEcon
namespace ArbEcon.Off
end ArbEcon.Off
namespace ZetaReflection
end ZetaReflection
namespace ZetaReflection.EMHigh
end ZetaReflection.EMHigh
/-  H1000Octant.lean -- lane h1000-integrate: the kernel-checked OCTANT PIECE, the evaluator side of
    brick K6c (`ArgHoriz`) for the horizontal edges `[2, -1] + i T` of the RvM rectangles.

    `ArgHoriz.hAH_of_octCert_boxes` reduces `argChangeHoriz ζ T 2 (-1) ∈ [L, H]` to an octant
    certificate: breakpoints `2 = p 0 > p 1 > … > p m = -1`, one octant label `k j` per piece, and
    the no-crossing facts `0 < octX (k j) ζ(x + i T)` for every `x` of piece `j`, plus two point
    enclosures at `x = 2` and `x = -1`.  This file proves the no-crossing fact of ONE piece from ONE
    run of the off-line evaluator (`EMZetaOfflineEval`, `p + 1` accumulators) at the piece center
    `c = σc + i tc` and ONE Boolean check run by `decide +kernel`:

      A1. `emCorr_sub_le_norm`, `norm_emCorr_le_norm` -- the correction-factor bounds of
          `EMZetaOfflineSlab` with `a ≤ ‖c - 1‖` in place of `a ≤ Im c` (so they hold near `s = 1`
          at small heights);
      A2. `emFinite_taylor_le_G` -- the Taylor model of the EM finite part for ANY real part of the
          center: `‖n^(-c)‖ ≤ G` for `n ≤ N` (`G = 1` for `σc ≥ 0`, `N^(-σc)` for `σc < 0`);
      B.  `pochNormSq_mono_abs`, `em_remainder_horiz` -- the order-(2K+1) remainder uniformly on a
          horizontal segment `xlo ≤ x ≤ xhi` (negative `x` allowed, `x > -2K`);
          `natCpow_norm_le_of_pow` -- the `G` certificate `Gd^q N^b ≤ Gn^q N^a`;
      C.  `octLo`, `octUp`, `sumOct`, `checkOct`, `checkOct_sound` -- the kernel check
          `Σ_{k=1}^p |octX (W_k)| r^k/k! + (|α| + |β|) F < octX (W_0)` on the evaluator balls;
      D.  `piece_octX_pos` -- THE PIECE: for every real `x` with `|x - σc| ≤ r`,
          `0 < ArgHoriz.octX kk (ζ(x + i tc))`.  Along a horizontal piece `h = x - σc` is REAL, so
          the octant projection of the Taylor polynomial is a real polynomial in `h` and only the
          projections `octX (W_k)` enter;
      E.  `abs_sub_le_of_mem_uIcc`, `budget_mono` -- small helpers for the generated certificates.

    Trust: every theorem is proved from its stated hypotheses; axioms [propext, Classical.choice,
    Quot.sound] (AxiomGuardAllZerosKernel_h1000).  No `sorry`.
    conjecture1_proved = False.  Finite interval arithmetic along finitely many segments; nothing
    here bears on the Riemann Hypothesis.
-/



open Complex ZetaReflection ZetaReflection.EMHigh
open scoped Nat Real

section
namespace H1000Oct
end H1000Oct
open H1000Oct

open ArbEcon ArbEcon.Off

/-! ## A1. The correction factor, with `a ≤ ‖c - 1‖`. -/





/-! ## A2. The Taylor model for any real part of the center. -/



/-! ## B. The remainder along a horizontal segment, and the `G` certificate. -/









/-! ## C. The kernel check of a piece. -/

































/-! ## D. The piece. -/





/-! ## E. Helpers for the generated certificates. -/







/-! ## F. Closed forms for the generated budgets (K ≤ 6), and the slab-cell wrapper. -/

theorem H1000Oct.cell_zeta_ne_zero_R (c : Cfg) (o : OCfg) (σc tc : ℝ) (hσ : σc = ((o.a : ℝ) - o.b) / o.q)
    (ht : tc = (c.tn : ℝ) / 2 ^ c.tq) (K N p : ℕ) (hK : 1 ≤ K) (hN : 2 ≤ N) (s1 s2 : StO)
    (h1 : InvO c σc tc (N - 1) s1) (h2 : InvO c σc tc N s2) (rn rd FN FD : ℕ)
    (hchk : checkCell c o K N p s1.acc s2.acc rn rd FN FD = true)
    (R L a U B Qr : ℝ) (r0 : ℕ) (hrR : (rn : ℝ) / rd ≤ R) (hL : (s2.lhi : ℝ) ≤ L * 2 ^ c.P)
    (hRL : R * L ≤ 1) (ha : 0 < a) (hta : a ≤ tc) (hσc : 0 ≤ σc) (hU0 : 0 ≤ U)
    (hU : (σc + (2 * K - 1 : ℝ)) ^ 2 + tc ^ 2 ≤ U ^ 2) (hQr0 : 0 ≤ Qr)
    (hQ : pochNormSq 1 B (2 * K + 1) ≤ Qr ^ 2) (hr0 : 0 < r0) (hr0N : r0 ^ 2 ≤ N)
    (hbudget : Cp p * (R * L) ^ (p + 1) * (((N : ℝ) - 1) + emcB K N a U)
        + 3 * corrVar K N R a U
        + CK K * Qr / ((N : ℝ) ^ (2 * K) * r0) / (((2 * K : ℕ) : ℝ) + 1 / 2) ≤ (FN : ℝ) / FD) :
    ∀ s : ℂ, ‖s - sOfG σc tc‖ ≤ (rn : ℝ) / rd → a ≤ s.im → s.im ≤ B → 1 / 2 ≤ s.re → s.re ≤ 1 →
      riemannZeta s ≠ 0 := by sorry
