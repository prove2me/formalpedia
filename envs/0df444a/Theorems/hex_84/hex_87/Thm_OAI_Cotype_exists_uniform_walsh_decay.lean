-- Prove2me | Theorems.hex_84.hex_87.Thm_OAI_Cotype_exists_uniform_walsh_decay
-- name    : OAI.Cotype.exists_uniform_walsh_decay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T21:19:06.707447+00:00
-- url     : https://prove2.me/theorems/84871f79-0625-4fe0-8287-1b90c40ba9a9
-- title:
--   Uniform geometric decay of Walsh norms for finite-rank operators
-- statement:
--   These notions belong to a proof that a real Banach space $X$ with the approximation property is K-convex (the Rademacher projection is bounded on $L_2(\{\pm1\}^n;X)$ uniformly in $n$) if and only if $X$ and its dual $X^*$ both have finite cotype. The converse direction shows that such $X$ has nontrivial type, i.e. does not contain $\ell_1^n$ uniformly, and then derives K-convexity from a power-gap estimate for commuting coordinate projections. A normed space $Z$ satisfies the fixed cotype bound of length $m$ with constant $D$ if $\bigl(\sum_{i\le m}\|z_i\|^2\bigr)^{1/2}\le D\bigl(\mathbb E\|\sum_{i\le m}\varepsilon_iz_i\|^2\bigr)^{1/2}$ for all $z_1,\dots,z_m\in Z$. Let $d(m)=\lceil2\log_2m\rceil$, and let $D_g,D_f\ge1$ satisfy $4\le d(m)<m$ and $80\,d(m)(d(m)+1)^2\le\min\bigl(\sqrt m/(48D_g),\sqrt m/(48D_f)\bigr)$. There is $n_0>4m$ such that $\rho(N)=(1/2)^{\lfloor(N-n_0)/(2m)\rfloor}\to0$ and the following holds. Let $X$ be a real Banach space with $X^*$ satisfying the fixed cotype bound of length $m$ with constant $D_g$, and $Y$ one with constant $D_f$. For every finite-rank operator $T:X\to Y$, $\omega_n(T)\le\frac12\omega_{n-2m}(T)$ for all $n\ge n_0$, and
--   $$
--   \omega_N(T)\le\rho(N)\,\|T\|\qquad\text{for all }N .
--   $$
--
--   The decay rate is uniform over all finite-rank operators between such spaces.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/Cotype/UniformDecay.lean#L49-L97

import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification
import Definitions.hex_9a.hex_93.Def_OAI_Analysis_Cotype_TypeCotypeDuality
import Definitions.hex_c1.hex_1f.Def_OAI_Analysis_Cotype_Rectangles
import Definitions.hex_6f.hex_bf.Def_OAI_Analysis_Cotype_BinaryRank
import Definitions.hex_d5.hex_30.Def_OAI_Analysis_Cotype_BiasedFourier
import Definitions.hex_53.hex_89.Def_OAI_Analysis_Cotype_Damping
import Definitions.hex_ab.hex_83.Def_OAI_Analysis_Cotype_WalshExactPairing
import Definitions.hex_cb.hex_0f.Def_OAI_Analysis_Cotype_WalshSymmetry
import Definitions.hex_b2.hex_21.Def_OAI_Analysis_Cotype_CubeCoordinateProjections
import Definitions.hex_39.hex_dc.Def_OAI_Analysis_Cotype_CubeFirstChaos
import Definitions.hex_10.hex_ea.Def_OAI_Analysis_Cotype_FrameOrbit
import Definitions.hex_ea.hex_93.Def_OAI_Analysis_Cotype_BinaryCoordinates
import Definitions.hex_2f.hex_61.Def_OAI_Analysis_Cotype_WalshFrameOrbit
import Definitions.hex_27.hex_b6.Def_OAI_Analysis_Cotype_FrameFeasibility
import Definitions.hex_29.hex_4c.Def_OAI_Analysis_Cotype_EquivariantLifts
import Definitions.hex_27.hex_bb.Def_OAI_Analysis_Cotype_DualAction
import Definitions.hex_10.hex_67.Def_OAI_Analysis_Cotype_EquivariantPairing
import Definitions.hex_73.hex_1f.Def_OAI_Analysis_Cotype_FrameLifts
import Definitions.hex_19.hex_e0.Def_OAI_Analysis_Cotype_L2MomentLifts
import Definitions.hex_31.hex_7e.Def_OAI_Analysis_Cotype_FiniteLevelTower
import Definitions.hex_36.hex_76.Def_OAI_Analysis_Cotype_WeightedCompact
import Definitions.hex_60.hex_b4.Def_OAI_Analysis_Cotype_CompactQuotient
import Definitions.hex_65.hex_dd.Def_OAI_Analysis_Cotype_GrowthTuplePairing
import Definitions.hex_17.hex_eb.Def_OAI_Analysis_Cotype_PatternPairing
import Definitions.hex_f4.hex_5d.Def_OAI_Analysis_Cotype_TaggedFrames
import Definitions.hex_d4.hex_11.Def_OAI_Analysis_Cotype_CoefficientTarget
import Definitions.hex_c9.hex_a0.Def_OAI_Analysis_Cotype_DampedPolynomial
import Definitions.hex_6d.hex_21.Def_OAI_Analysis_Cotype_GroupedPolynomial
import Definitions.hex_91.hex_88.Def_OAI_Analysis_Cotype_ProjectionCoefficients
import Definitions.hex_55.hex_ee.Def_OAI_Analysis_Cotype_PatternNormalization
import Definitions.hex_cd.hex_fd.Def_OAI_Analysis_Cotype_PatternProjections
import Definitions.hex_2f.hex_54.Def_OAI_Analysis_Cotype_DeletedTail
import Definitions.hex_3b.hex_f7.Def_OAI_Analysis_Cotype_ChebyshevBounds
import Definitions.hex_06.hex_0a.Def_OAI_Analysis_Cotype_ChebyshevTruncation
import Definitions.hex_6e.hex_6c.Def_OAI_Analysis_Cotype_BivariateSplit
import Definitions.hex_06.hex_95.Def_OAI_Analysis_Cotype_ProjectionDerivatives
import Definitions.hex_bb.hex_62.Def_OAI_Analysis_Cotype_MixedDerivative
import Definitions.hex_1c.hex_b6.Def_OAI_Analysis_Cotype_CoefficientCompactness
import Definitions.hex_92.hex_5f.Def_OAI_Analysis_Cotype_GrowthScalarData
import Definitions.hex_f8.hex_3d.Def_OAI_Analysis_Cotype_TaggedCoefficient
import Definitions.hex_09.hex_c4.Def_OAI_Analysis_Cotype_RankWalsh
import Definitions.hex_88.hex_6c.Def_OAI_Analysis_Cotype_UniformDecay

open OAI OAI.Cotype
universe u v

theorem OAI.Cotype.exists_uniform_walsh_decay (m : ℕ) (Dg Df : ℝ)
    (hDg1 : 1 ≤ Dg) (hDf1 : 1 ≤ Df)
    (hcut : 4 ≤ degreeCutoff m) (hcutm : degreeCutoff m < m)
    (hsize : 80 * (degreeCutoff m : ℝ) * (degreeCutoff m + 1 : ℝ)^2 ≤
      min ((m : ℝ)*(1/(2*24*Dg*Real.sqrt m))) ((m : ℝ)*(1/(2*24*Df*Real.sqrt m)))) :
    ∃ n₀ : ℕ, 4*m < n₀ ∧
      Filter.Tendsto (uniformDecayRate m n₀) Filter.atTop (nhds 0) ∧
      ∀ (X : Type u) (Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y),
        FixedCotypeBound (X →L[ℝ] ℝ) m Dg → FixedCotypeBound Y m Df →
        FiniteDimensional ℝ (LinearMap.range T.toLinearMap) →
        (∀ n, n₀ ≤ n → walshNorm n T ≤ (1/2)*walshNorm (n-2*m) T) ∧
        ∀ N, walshNorm N T ≤ uniformDecayRate m n₀ N * ‖T‖ := by sorry
