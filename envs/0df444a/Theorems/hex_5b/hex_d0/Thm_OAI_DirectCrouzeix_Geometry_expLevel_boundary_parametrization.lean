-- Prove2me | Theorems.hex_5b.hex_d0.Thm_OAI_DirectCrouzeix_Geometry_expLevel_boundary_parametrization
-- name    : OAI.DirectCrouzeix.Geometry.expLevel_boundary_parametrization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T06:27:00.246025+00:00
-- url     : https://prove2.me/theorems/5bd0a77d-6796-4a66-bf62-bf3537a7a69f
-- title:
--   Holomorphic chart straightening the level curve $E=1$ of an exponential sum, with $\{E<1\}$ on the upper side
-- statement:
--   Let $\iota$ be a finite index set, let $v=(v_i)_{i\in\iota}$ be complex numbers and $b=(b_i)_{i\in\iota}$ real numbers. Regard $\mathbb{C}$ as the Euclidean plane with the real inner product $\langle w,z\rangle=\operatorname{Re}(\overline{w}\,z)=\operatorname{Re}w\,\operatorname{Re}z+\operatorname{Im}w\,\operatorname{Im}z$, and consider the exponential sum
--
--   $$
--   E(z)=\sum_{i\in\iota}\exp\bigl(\langle v_i,z\rangle+b_i\bigr),\qquad z\in\mathbb{C},
--   $$
--
--   which is a smooth convex function from $\mathbb{C}$ to $\mathbb{R}$.
--
--   **Theorem.** Let $p,a\in\mathbb{C}$ satisfy $E(p)=1$ and $E(a)<1$. Then there is a function $H:\mathbb{C}\to\mathbb{C}$ that is complex-analytic at $0$ (it is given by a convergent power series in a neighbourhood of $0$) with
--
--   $$
--   H(0)=p,\qquad H'(0)\neq0,
--   $$
--
--   and there is a neighbourhood $N$ of $0$ in $\mathbb{C}$ such that for every $z\in N$
--
--   $$
--   E(H(z))<1\iff\operatorname{Im}z>0,\qquad\qquad E(H(z))>1\iff\operatorname{Im}z<0 .
--   $$
--
--   Consequently, for $z\in N$ one has $E(H(z))=1$ exactly when $z$ is real.
--
--   Thus near any point $p$ of the level curve $\{E=1\}$ there is a holomorphic local coordinate in which this curve becomes the real axis, the sublevel region $\{E<1\}$ becomes the upper half-plane and the region $\{E>1\}$ becomes the lower half-plane. The point $a$ with $E(a)<1$ only serves to guarantee that $p$ is not a critical point of $E$. Charts of this kind show that the boundary of the convex domain $\{E<1\}$ is a real-analytic curve, which is what is needed to continue Riemann maps of such domains, or of their exteriors, analytically across the boundary.
--
--   **Formalization Note** The exponential sum is `expLevel v b`, with $\langle v_i,z\rangle$ written `inner ℝ (v i) z` for $\mathbb{C}$ viewed as a real inner product space, and the index type carries a `Fintype` instance. Analyticity is `AnalyticAt ℂ H 0`, $H'(0)$ is the complex derivative `deriv H 0`, and the two equivalences are asserted eventually in the neighbourhood filter `𝓝 0`. The function $H$ is defined on all of $\mathbb{C}$, but only its behaviour near $0$ is constrained.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/BoundaryParametrization.lean#L39-L129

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

open OAI OAI.DirectCrouzeix OAI.DirectCrouzeix.Geometry
universe u_137
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal NNReal ComplexConjugate
open Filter Metric Set
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
variable {ι : Type u_137} [Fintype ι]

theorem OAI.DirectCrouzeix.Geometry.expLevel_boundary_parametrization (v : ι → ℂ) (b : ι → ℝ) {p a : ℂ}
    (hp : expLevel v b p = 1) (ha : expLevel v b a < 1) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = p ∧ deriv H 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 0, (expLevel v b (H z) < 1 ↔ 0 < z.im) ∧
        (1 < expLevel v b (H z) ↔ z.im < 0)) := by sorry
