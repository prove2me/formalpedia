-- Prove2me | Theorems.hex_9e.hex_54.Thm_OAI_DirectCrouzeix_Geometry_expLevel_first_order
-- name    : OAI.DirectCrouzeix.Geometry.expLevel_first_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T06:24:15.832501+00:00
-- url     : https://prove2.me/theorems/9e543309-6926-449e-8de5-804604216ca6
-- title:
--   Tangent-plane inequality for a sum of exponentials of real-affine functions on $\mathbb{C}$
-- statement:
--   Let $\iota$ be a finite index set, and let $v_i\in\mathbb{C}$ and $b_i\in\mathbb{R}$ for $i\in\iota$. Regard $\mathbb{C}$ as the Euclidean plane with the real inner product
--   $$
--   \langle u,z\rangle=\operatorname{Re}(\overline{u}\,z)=\operatorname{Re}u\,\operatorname{Re}z+\operatorname{Im}u\,\operatorname{Im}z ,
--   $$
--   and define $L:\mathbb{C}\to\mathbb{R}$ and $\nabla L:\mathbb{C}\to\mathbb{C}$ by
--   $$
--   L(z)=\sum_{i\in\iota}e^{\langle v_i,z\rangle+b_i},\qquad \nabla L(z)=\sum_{i\in\iota}e^{\langle v_i,z\rangle+b_i}\,v_i .
--   $$
--   Then for all $z,w\in\mathbb{C}$
--
--   $$
--   L(z)+\langle\nabla L(z),\,w-z\rangle\le L(w).
--   $$
--
--   The vector $\nabla L(z)$ is the gradient of $L$ at $z$ with respect to this inner product, so the inequality says that the tangent plane to the graph of $L$ at any point lies below the graph; it is the first-order form of the convexity of $L$. Two direct consequences are used later: $\nabla L(p)\neq0$ whenever $L(p)=1$ and $L(a)<1$ for some $a$, so the level curve $\{L=1\}$ has no critical points as soon as $\{L<1\}$ is nonempty; and if $L(p)=1$, the sublevel set $\{L\le1\}$ lies in the half-plane $\{w:\langle\nabla L(p),w-p\rangle\le0\}$.
--
--   **Formalization Note** $L$ and $\nabla L$ are `expLevel v b` and `expGradient v b` with `v : ι → ℂ`, `b : ι → ℝ` and `[Fintype ι]`, and $\langle\cdot,\cdot\rangle$ is `inner ℝ` on $\mathbb{C}$. For empty $\iota$ both sides of the inequality are $0$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/ExponentialLevels.lean#L55-L68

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
universe u_135 u_136 u_137
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal NNReal ComplexConjugate
open Filter Metric Set
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
variable {ι : Type u_135} [Fintype ι]

theorem OAI.DirectCrouzeix.Geometry.expLevel_first_order (v : ι → ℂ) (b : ι → ℝ) (z w : ℂ) :
    expLevel v b z + inner ℝ (expGradient v b z) (w-z) ≤ expLevel v b w := by sorry
