-- Prove2me | Theorems.hex_8a.hex_40.Thm_OAI_DirectCrouzeix_Geometry_negative_vertical_level_side
-- name    : OAI.DirectCrouzeix.Geometry.negative_vertical_level_side
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T06:21:28.278076+00:00
-- url     : https://prove2.me/theorems/8a40f8c4-3aae-4460-9981-72971dc58f3e
-- title:
--   Sides of a level curve that contains a real interval and has negative vertical derivative
-- statement:
--   Let $f:\mathbb{C}\to\mathbb{R}$, regarded as a function of the two real variables $x=\operatorname{Re}z$ and $y=\operatorname{Im}z$, be continuously differentiable on a neighbourhood of $0$. Assume that its derivative at $0$ in the direction of the vector $i$ is negative,
--   $$
--   Df(0)[i]=\frac{\partial f}{\partial y}(0)<0,
--   $$
--   and that $f(x)=1$ for all real numbers $x$ in some neighbourhood of $0$. Then there is $r>0$ such that for every $z\in\mathbb{C}$ with $|z|<r$
--
--   $$
--   f(z)<1\iff\operatorname{Im}z>0\qquad\text{and}\qquad f(z)>1\iff\operatorname{Im}z<0 .
--   $$
--
--   So, within the disk $|z|<r$, the level set $\{f=1\}$ is exactly the real axis, the sublevel set $\{f<1\}$ is the upper half and the superlevel set $\{f>1\}$ is the lower half. This is used to decide on which side of a boundary curve, after it has been straightened to the real axis by an analytic change of variables, a sublevel domain lies, which is the side condition required of an analytic boundary chart.
--
--   **Formalization Note** The regularity hypothesis is `ContDiffAt ℝ 1 f 0`, i.e. $f$ is differentiable with continuous derivative on a neighbourhood of $0$; the derivative condition is `fderiv ℝ f 0 Complex.I < 0`, the real Fréchet derivative at $0$ evaluated at the vector $i$; and real numbers are embedded in $\mathbb{C}$ by the usual coercion.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/AnalyticCharts.lean#L130-L181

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

open OAI OAI.DirectCrouzeix OAI.DirectCrouzeix.Geometry
universe u_133 u_134 u_135
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal NNReal ComplexConjugate
open Filter Metric Set
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate

theorem OAI.DirectCrouzeix.Geometry.negative_vertical_level_side {f : ℂ → ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (hd : fderiv ℝ f 0 Complex.I < 0)
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, f (x:ℂ) = 1) :
    ∃ r > 0, ∀ z ∈ ball (0:ℂ) r, (f z < 1 ↔ 0 < z.im) ∧ (1 < f z ↔ z.im < 0) := by sorry
