-- Prove2me | Theorems.hex_65.hex_28.Thm_Young_Hybrid_exists_family_kernel_bound
-- name    : Young.Hybrid.exists_family_kernel_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:59.332618+00:00
-- url     : https://prove2.me/theorems/65285410-fd52-5883-baf6-81946f84fd8f
-- title:
--   The family bound with the separated kernel
-- statement:
--   **The family bound with the separated kernel.** There is an absolute $C$ such that, for $0 \le  Re s \le  2$, $M, V > 0$, $L = min(V/M, 1)$ and $\Delta (R, \ell , 2s', N) \le  D$ with $s' \ge  max(4T, 2\pi /L)$, the $\chi $-family of bilinear forms with the weight $ŵ_T(L(u,v)) fSep(ptSep(M, V, u_1v_2, v_1u_2))$ is at most $K C (1+|s|)^4 B T L D (\|A\|^2 + \|A'\|^2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyKernel`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyKernel.lean#L65-L132

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset MeasureTheory Filter Complex
open scoped ComplexConjugate FourierTransform
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.exists_family_kernel_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T B : ℝ), 0 < T →
    (∀ x, w.w x ≤ B) → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (R N : ℝ) (κ : ℕ → ℂ) (K : ℝ), (∀ c, ‖κ c‖ ≤ K) →
    ∀ (A A' : ℕ × ℕ → ℂ) (s : ℂ), 0 ≤ s.re → s.re ≤ 2 → ∀ M V : ℝ, 0 < M → 0 < V →
    ∀ sb D : ℝ, 4 * T ≤ sb → 2 * Real.pi / min (V / M) 1 ≤ sb →
    YoungBound allΘ R ℓ (2 * sb) N D →
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
          fSep omega0 omega0 (V / M) s (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)) else 0‖ ≤
      K * (C * (1 + ‖s‖) ^ 4 * B * (T * min (V / M) 1) *
        (D * (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2))) := by sorry
