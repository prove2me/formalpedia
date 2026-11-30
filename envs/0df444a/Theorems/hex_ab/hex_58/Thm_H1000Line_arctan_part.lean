-- Prove2me | Theorems.hex_ab.hex_58.Thm_H1000Line_arctan_part
-- name    : H1000Line.arctan_part
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T07:54:30.228742+00:00
-- url     : https://prove2.me/theorems/ab583b85-2937-4cfb-8a59-915e21d9d7fe
-- title:
--   Integer bracket for the arctangent phase term
-- statement:
--   Let $t_n,t_q\in\mathbb N$ with $t_n\ge1$, set $t=t_n/2^{t_q}$, and let
--   $\operatorname{ONE},P_{8,\mathrm{lo}},P_{8,\mathrm{hi}}$ and integer floor/ceiling
--   division be the defined certificate constants and operations. Then
--   $$\operatorname{fdiv}(2^{t_q}\operatorname{ONE},8t_n)
--   -\operatorname{cdiv}(2^{3t_q}\operatorname{ONE},96t_n^3)-P_{8,\mathrm{hi}}
--   \le-2^{64}\frac{\arctan(2t)}4
--   \le\operatorname{cdiv}(2^{t_q}\operatorname{ONE},8t_n)-P_{8,\mathrm{lo}}.$$
--   This brackets the arctangent contribution to the phase.
-- source:
--   https://github.com/DrMurphyIsIn/Arda/blob/af4fde8972eb6d4e78c7d9a95933b18b81adf52d/telperion/examples/zeta_reflection/lean/H1000Phase.lean#L329-L379

import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_c4.hex_e4.Def_ArdaRH65K_RSTheta
import Definitions.hex_27.hex_51.Def_ArdaRH65K_ThetaConverge
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_45.hex_81.Def_ArdaRH65K_Turing121_ArctanTaylor
import Definitions.hex_6b.hex_7b.Def_ArdaRH65K_Turing121_DiffractionCore
import Definitions.hex_13.hex_8e.Def_ArdaRH65K_Turing121_DlvpTheta
import Definitions.hex_0b.hex_d7.Def_ArdaRH65K_Turing121_DlvpZetaRateEffective
import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh
import Definitions.hex_a7.hex_2c.Def_ArdaRH65K_Turing121_EMZetaHighCheck
import Definitions.hex_b8.hex_ef.Def_ArdaRH65K_Turing121_EMZetaTail
import Definitions.hex_d4.hex_97.Def_ArdaRH65K_Turing121_H1000Phase
import Definitions.hex_47.hex_ff.Def_ArdaRH65K_Turing121_KernelGammaEnvelope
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
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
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
import Theorems.hex_b7.hex_ef.Thm_ArctanTaylor_arctan_le_self
import Theorems.hex_e9.hex_14.Thm_ArctanTaylor_self_sub_cube_le_arctan
namespace ArbEcon
end ArbEcon
namespace ArbEcon.OrderK
end ArbEcon.OrderK
/-  H1000Phase.lean -- the Riemann-Siegel phase at a rational height, as kernel-checkable integer
    bounds (lane h1000-prep; consumed by `H1000Line`).

    For `t = tn / 2^tq` and the branch limit `Λ = lim imLnVal (1/4) (t/2)` (the one
    `KernelGammaEnvelope.gLine_decomp_explicit` exposes), `phase_sound` gives

        phaseLo tn tq k nl ≤ (Λ - (t/2) log π) · 2^64 ≤ phaseHi tn tq k nl,

    where `phaseLo`, `phaseHi` are plain `Int`/`Nat` computations (the kernel evaluates them) of the
    height-uniform bracket `RSTheta.theta_bracket`:
        thetaS t - 1/(2t) ≤ Λ - (t/2) log π ≤ thetaS t,
        thetaS t = (t/4) log (1/16 + t²/4) - (1/4) arctan (2t) - t/2 - (t/2) log π.
    Ingredients: `log (1/16 + t²/4) = (k - 2tq - 4) log 2 - log (1 - (A - 2^k)/A)`, `A = 4^tq + 4 tn²`
    (`log_inner_eq`); the fixed-point series of `-log (1 - x)` with Mathlib's geometric remainder
    `Real.abs_log_sub_add_sum_range_le` (`lnBox_sound`); `log 2`, `log π` from `RSTheta.log2_box`,
    `logpi_box`; `π` from `Real.pi_gt_d20`, `pi_lt_d20`; `arctan (2t) = π/2 - arctan w` with
    `w - w³/3 ≤ arctan w ≤ w` (`ArctanTaylor`).  Every rounding is outward (`fdiv`, `cdiv`).

    Trust: axioms [propext, Classical.choice, Quot.sound] (AxiomGuardH1000Line.lean); no `sorry`.
    conjecture1_proved = False.  Elementary enclosures of one special-function value; nothing here
    bears on the Riemann Hypothesis.
-/






open Real Filter Topology
open ArbEcon ArbEcon.OrderK

section
namespace H1000Line
end H1000Line
open H1000Line

noncomputable section

/-! ## A. Floor and ceiling division of an integer by a positive natural. -/









/-! ## B. The series `-log (1 - a/b) = Σ_j (a/b)^(j+1)/(j+1)` in fixed point (scale `2^64`). -/





















/-! ## C. Scaled constants: `log 2`, `log π`, `π/8`, `2π` at scale `2^64`. -/


















/-! ## D. The Riemann-Siegel phase `φ = Λ - (t/2) log π` at `t = tn / 2^tq`. -/

theorem H1000Line.arctan_part {tn tq : ℕ} (htn : 1 ≤ tn) :
    ((fdiv ((2 ^ tq * ONE : ℕ) : ℤ) (8 * tn) : ℤ) : ℝ)
        - ((cdiv ((2 ^ tq * 2 ^ tq * 2 ^ tq * ONE : ℕ) : ℤ) (96 * tn * tn * tn) : ℤ) : ℝ)
        - (P8HI : ℝ)
      ≤ -(1 / 4) * Real.arctan (2 * ((tn : ℝ) / 2 ^ tq)) * 2 ^ 64 ∧
    -(1 / 4) * Real.arctan (2 * ((tn : ℝ) / 2 ^ tq)) * 2 ^ 64
      ≤ ((cdiv ((2 ^ tq * ONE : ℕ) : ℤ) (8 * tn) : ℤ) : ℝ) - (P8LO : ℝ) := by sorry
