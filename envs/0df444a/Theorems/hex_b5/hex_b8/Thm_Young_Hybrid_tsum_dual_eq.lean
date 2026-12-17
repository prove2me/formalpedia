-- Prove2me | Theorems.hex_b5.hex_b8.Thm_Young_Hybrid_tsum_dual_eq
-- name    : Young.Hybrid.tsum_dual_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:22.262638+00:00
-- url     : https://prove2.me/theorems/b5b8ae29-5e27-587a-9653-db3b566cde38
-- title:
--   The Mellin shift for the r1-series
-- statement:
--   **The Mellin shift for the $r_1$-series** (Lemma 5.1 with the dual weight). With $X = 2a$, $(Qk/(4a))/\varphi (c) \sum _s zCoef_{c,d}(s) w^♯(s/X)$ is $\varphi (c)^{-1} (Qk/2) [w̃^♯(1) P(1) \nu _c(1) \delta _d(1) + (1/2\pi ) \int  w̃^♯(\varepsilon +iy) X^{\varepsilon +iy-1} Z_{c,d}(\varepsilon +iy) dy]$. The residue term does not depend on $a$, so it does not see $D$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyPrim`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyPrim.lean#L307-L336

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset ArithmeticFunction
open scoped ComplexConjugate
open Young
open Young.Hybrid
open Complex

theorem Young.Hybrid.tsum_dual_eq (w : YWeight) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1) {c d : ℕ}
    (hc : c ≠ 0) (hd : d ≠ 0) (Q k : ℝ) :
    ((Q * k / (4 * a) : ℝ) : ℂ) / (c.totient : ℂ) *
        ∑' s : ℕ, zCoef c d s * (wDual w).w (s / (2 * a)) =
      (c.totient : ℂ)⁻¹ * (((Q * k / 2 : ℝ) : ℂ) *
        (mellinW (wDual w) 1 * (eProd 1 * nuFac c 1 * deltaFac c d 1) +
          1 / (2 * Real.pi) * ∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
            ((2 * a : ℝ) : ℂ) ^ (ε + y * I - 1) * zCont c d (ε + y * I))) := by sorry
