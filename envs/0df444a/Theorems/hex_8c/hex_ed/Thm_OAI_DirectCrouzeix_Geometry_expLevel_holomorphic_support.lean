-- Prove2me | Theorems.hex_8c.hex_ed.Thm_OAI_DirectCrouzeix_Geometry_expLevel_holomorphic_support
-- name    : OAI.DirectCrouzeix.Geometry.expLevel_holomorphic_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T06:41:07.449166+00:00
-- url     : https://prove2.me/theorems/8ceda503-d157-4182-b670-76003c88ac7a
-- title:
--   The vector $\zeta\psi'(\zeta)$ is an outward normal of an exponential-sum sublevel set at the boundary point $\psi(\zeta)$
-- statement:
--   Identify $\mathbb{C}$ with the Euclidean plane $\mathbb{R}^2$ and write $\langle z,w\rangle=\operatorname{Re}(\overline{z}\,w)$ for the real inner product. Let $I$ be a finite index set, let $v_i\in\mathbb{C}$ and $b_i\in\mathbb{R}$ for $i\in I$, and consider the exponential sum
--
--   $$
--   \varphi(z)=\sum_{i\in I}\exp\big(\langle v_i,z\rangle+b_i\big),\qquad z\in\mathbb{C}.
--   $$
--
--   Assume that $\varphi(a)<1$ for some point $a\in\mathbb{C}$. Let $\psi:\mathbb{C}\to\mathbb{C}$ be a function and $\zeta\in\mathbb{C}$ a point with $|\zeta|=1$ such that
--
--   1. $\psi$ is complex differentiable at $\zeta$ and $\psi'(\zeta)\neq0$;
--   2. $\varphi(\psi(\eta))=1$ for every $\eta\in\mathbb{C}$ with $|\eta|=1$;
--   3. $\varphi(\psi(\eta))\ge1$ for every $\eta\in\mathbb{C}$ with $|\eta|\ge1$.
--
--   Then for every $w\in\mathbb{C}$ with $\varphi(w)\le1$,
--
--   $$
--   \big\langle \zeta\,\psi'(\zeta),\ \psi(\zeta)-w\big\rangle=\operatorname{Re}\Big(\overline{\zeta\,\psi'(\zeta)}\,\big(\psi(\zeta)-w\big)\Big)\ \ge\ 0 .
--   $$
--
--   Equivalently, the sublevel set $\Omega=\{w\in\mathbb{C}:\varphi(w)\le1\}$ is contained in the closed half-plane $\{w:\langle\zeta\psi'(\zeta),\,w-\psi(\zeta)\rangle\le0\}$: the vector $\zeta\psi'(\zeta)$, which is the image under $\psi'(\zeta)$ of the outward radial direction $\zeta$ of the unit circle, is an outward normal of $\Omega$ at the boundary point $\psi(\zeta)$.
--
--   The typical application is to an exterior conformal map $\psi$ that sends the unit circle onto the level curve $\{\varphi=1\}$ and the exterior of the unit disk outside $\Omega$. The inequality converts the convexity of $\Omega$ into the sign conditions $\operatorname{Re}\big(\overline{n}\,(\psi(\zeta)-w)\big)\ge0$, with $n=\zeta\psi'(\zeta)$, that are needed for operator-theoretic estimates on such domains, for instance positivity of the Hermitian part of $n\,(\psi(\zeta)I-A)^{-1}$ when the numerical range of a matrix $A$ lies in $\Omega$, or nonnegativity of a boundary kernel built from $\psi$.
--
--   **Formalization Note** The index type is an arbitrary `Fintype` and the inner product is Mathlib's real inner product `inner ℝ` on $\mathbb{C}$, which equals $\operatorname{Re}(\overline{z}w)$. No regularity of $\psi$ away from $\zeta$ is assumed: differentiability enters only as `HasDerivAt ψ (deriv ψ ζ) ζ` (a complex derivative at the single point $\zeta$) together with `deriv ψ ζ ≠ 0`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/ExponentialSupport.lean#L87-L149

import Mathlib
import Definitions.hex_10.hex_69.Def_DirectCrouzeix
import Definitions.hex_52.hex_ec.Def_OAI_Analysis_DirectCrouzeix_PositiveBlocks
import Definitions.hex_b9.hex_37.Def_OAI_Analysis_DirectCrouzeix_Resolvent
import Definitions.hex_1a.hex_62.Def_OAI_Analysis_DirectCrouzeix_PolynomialCalculus
import Definitions.hex_b8.hex_03.Def_OAI_Analysis_DirectCrouzeix_HilbertSchmidt
import Definitions.hex_3e.hex_43.Def_OAI_Analysis_DirectCrouzeix_SingularPairs
import Definitions.hex_29.hex_32.Def_OAI_Analysis_DirectCrouzeix_Sharpness
import Definitions.hex_70.hex_77.Def_OAI_Analysis_DirectCrouzeix_CircleFourier
import Definitions.hex_0f.hex_15.Def_OAI_Analysis_DirectCrouzeix_BoundaryEnergy
import Definitions.hex_d8.hex_d4.Def_OAI_Analysis_DirectCrouzeix_PolynomialEnergy
import Definitions.hex_3c.hex_a5.Def_OAI_Analysis_DirectCrouzeix_CompactIntegrals
import Definitions.hex_bf.hex_61.Def_OAI_Analysis_DirectCrouzeix_DividedDifferences
import Definitions.hex_2d.hex_d7.Def_OAI_Analysis_DirectCrouzeix_TaylorFourier
import Definitions.hex_4d.hex_1c.Def_OAI_Analysis_DirectCrouzeix_FaberPolynomials
import Definitions.hex_94.hex_ff.Def_OAI_Analysis_DirectCrouzeix_BoundaryKernel
import Definitions.hex_ba.hex_9a.Def_OAI_Analysis_DirectCrouzeix_KernelContraction
import Definitions.hex_91.hex_ee.Def_OAI_Analysis_DirectCrouzeix_FaberEnergy
import Definitions.hex_b9.hex_39.Def_OAI_Analysis_DirectCrouzeix_FaberCalculus
import Definitions.hex_11.hex_a7.Def_OAI_Analysis_DirectCrouzeix_NormalFamilies
import Definitions.hex_4d.hex_22.Def_OAI_Analysis_DirectCrouzeix_ExtremalEmbedding
import Definitions.hex_04.hex_1b.Def_OAI_Analysis_DirectCrouzeix_DiskMapping
import Definitions.hex_3a.hex_9d.Def_OAI_Analysis_DirectCrouzeix_PoissonBoundary
import Definitions.hex_a6.hex_2d.Def_OAI_Analysis_DirectCrouzeix_HarmonicReflection
import Definitions.hex_c7.hex_28.Def_OAI_Analysis_DirectCrouzeix_HolomorphicReflection
import Definitions.hex_eb.hex_a8.Def_OAI_Analysis_DirectCrouzeix_ConformalCollar
import Definitions.hex_8a.hex_fb.Def_OAI_Analysis_DirectCrouzeix_AnalyticCharts
import Definitions.hex_3a.hex_e2.Def_OAI_Analysis_DirectCrouzeix_ExponentialLevels
import Definitions.hex_81.hex_d1.Def_OAI_Analysis_DirectCrouzeix_InverseExterior
import Definitions.hex_e8.hex_14.Def_OAI_Analysis_DirectCrouzeix_SupportNets
import Definitions.hex_6a.hex_52.Def_OAI_Analysis_DirectCrouzeix_Convexity

open OAI OAI.DirectCrouzeix OAI.DirectCrouzeix.Geometry
universe u_143
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal NNReal ComplexConjugate
open Filter Metric Set
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set
open scoped ComplexConjugate Matrix

theorem OAI.DirectCrouzeix.Geometry.expLevel_holomorphic_support {ι : Type u_143} [Fintype ι]
    (v : ι → ℂ) (b : ι → ℝ) {a : ℂ} (ha : expLevel v b a < 1)
    {ψ : ℂ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hd : HasDerivAt ψ (deriv ψ ζ) ζ) (hdn : deriv ψ ζ ≠ 0)
    (hcircle : ∀ η : ℂ, ‖η‖ = 1 → expLevel v b (ψ η) = 1)
    (hout : ∀ η : ℂ, 1 ≤ ‖η‖ → 1 ≤ expLevel v b (ψ η))
    {w : ℂ} (hw : expLevel v b w ≤ 1) :
    0 ≤ inner ℝ (ζ*deriv ψ ζ) (ψ ζ-w) := by sorry
