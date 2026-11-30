-- Prove2me | Theorems.hex_83.hex_bf.Thm_HodgeComputer_FourPlusTwoResidual_exists_t4_current_on_core_dehomogenized_P
-- name    : HodgeComputer.FourPlusTwoResidual.exists_t4_current_on_core_dehomogenized_P
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T08:52:29.201968+00:00
-- url     : https://prove2.me/theorems/83bfab9b-80e9-491e-9f7a-e130483bc488
-- title:
--   Existence of a $t^4$ chart current on the dehomogenized core $P$
-- statement:
--   **Claim.** Let $K$ be a field of fractions of $R=\mathbb{C}[x_0,x_1,y_0,y_1]$, and let $\delta_i$ be derivations on $K$. Suppose $(a,s,t,P)$ are core ratio coordinates
--   $$
--   a\neq 0,\quad t\neq 0,\quad a^6\cdot P=\iota(H),\quad a^6\cdot t^3=\iota(x_0^3 y_0^3),
--   $$
--   and $(D_r,D_s,D_t)$ are $\delta$-frame compatible via `RatioChartDeltaFrame`. Then there exist rational components $q_r,q_s,q_t\in K$ such that $(D_r,D_s,D_t,a,s,t,P,q_r,q_s,q_t)$ is a `RatioChartT4Witness`: chart normalizations together with the twisted source identity of target $t^4$ for this dehomogenized core $P$.
--
--   **Role.** This is the hard geometric / Hermite–Padé residual of the WORMHOLE (MSC donors math.CA / math-ph, optionally math.AG Gauss–Manin): produce a contact-normalized flat section whose chart current has source $t^4$ for the *actual* core ratio $P=\iota(H)/a^6$, not the toy model $P=1$.
--
--   **Formalization Note.** Hypotheses `hP` and `hSrc` pin $P$ and $t$ to the core; `hFrame` supplies the ambient $\delta$-compatibility inherited from the parent leaf.
-- source:
--   HodgeComputer four-plus-two residual; Alpöge WORMHOLE / Hexagon MSC2020 math.CA+math-ph Hermite–Padé donor; geometric child of exists_chart_t4_current_for_core_ratio_P (bc11b521); strengthens exists_hermite_pade_flat_moment_section_e3 beyond P=1

import Definitions.hex_76.hex_da.Def_HodgeComputerFourPlusTwoRatioChartFrame
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.Basic

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial

theorem HodgeComputer.FourPlusTwoResidual.exists_t4_current_on_core_dehomogenized_P
    {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 4) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin 4) ℂ) K]
    (δ : Fin 4 → Derivation ℤ K K)
    (Dr Ds Dt : Derivation ℤ K K)
    (a s t P : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hP : a ^ 6 * P = algebraMap (MvPolynomial (Fin 4) ℂ) K core)
    (hSrc : a ^ 6 * t ^ 3 = algebraMap (MvPolynomial (Fin 4) ℂ) K coreSource)
    (hFrame : RatioChartDeltaFrame δ Dr Ds Dt a s t) :
    ∃ (qr qs qt : K), RatioChartT4Witness Dr Ds Dt a s t P qr qs qt := by sorry
