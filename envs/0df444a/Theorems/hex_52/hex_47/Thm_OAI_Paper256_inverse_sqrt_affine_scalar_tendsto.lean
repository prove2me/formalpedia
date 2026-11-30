-- Prove2me | Theorems.hex_52.hex_47.Thm_OAI_Paper256_inverse_sqrt_affine_scalar_tendsto
-- name    : OAI.Paper256.inverse_sqrt_affine_scalar_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T19:48:40.743793+00:00
-- url     : https://prove2.me/theorems/5247bdd0-76c7-4524-abc4-44f9ac38ac07
-- title:
--   Limit of $1/\sqrt{1+(t-1)\mu}$ as $t\to\infty$
-- statement:
--   Let $\mu$ be a real number with $\mu\ge 0$. Then, as the real variable $t$ tends to $+\infty$,
--   $$
--   \lim_{t\to+\infty}\frac{1}{\sqrt{1+(t-1)\mu}}=\begin{cases}1, & \mu=0,\\ 0, & \mu>0.\end{cases}
--   $$
--
--   The limit is the indicator function of $\{0\}$ evaluated at $\mu$. Applied to the eigenvalues $\mu$ of a positive semidefinite matrix $H$, it is the scalar input showing that the inverse square roots of $I+(t-1)H$ converge to the orthogonal projection onto $\ker H$.
--
--   **Formalization Note** The expression is defined for every real $t$ through Lean's conventions $\sqrt{x}=0$ for $x<0$ and $0^{-1}=0$; for $t\ge 1$ the radicand is at least $1$, so these conventions do not affect the limit, which is taken along the filter `atTop`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/HyperbolicCones/SpectralContinuity.lean#L35-L48

import Mathlib
import Definitions.hex_41.hex_a9.Def_HyperbolicCones
import Definitions.hex_62.hex_c7.Def_OAI_Analysis_HyperbolicCones_Model
import Definitions.hex_e1.hex_12.Def_OAI_Analysis_HyperbolicCones_MatrixBasic
import Definitions.hex_7c.hex_b8.Def_OAI_Analysis_HyperbolicCones_MatrixLinear
import Definitions.hex_34.hex_75.Def_OAI_Analysis_HyperbolicCones_PencilConjugation
import Definitions.hex_29.hex_4d.Def_OAI_Analysis_HyperbolicCones_PencilBlocks
import Definitions.hex_b3.hex_f5.Def_OAI_Analysis_HyperbolicCones_RawBlocks
import Definitions.hex_a2.hex_4b.Def_OAI_Analysis_HyperbolicCones_KernelSpectrum
import Definitions.hex_a8.hex_8b.Def_OAI_Analysis_HyperbolicCones_PencilTopology
import Definitions.hex_db.hex_eb.Def_OAI_Analysis_HyperbolicCones_SplitBasic
import Definitions.hex_67.hex_0d.Def_OAI_Analysis_HyperbolicCones_SplitFrame
import Definitions.hex_18.hex_53.Def_OAI_Analysis_HyperbolicCones_CongruenceMaps
import Definitions.hex_d6.hex_14.Def_OAI_Analysis_HyperbolicCones_BlockNormalization
import Definitions.hex_87.hex_0f.Def_OAI_Analysis_HyperbolicCones_BlockReduction
import Definitions.hex_a9.hex_34.Def_OAI_Analysis_HyperbolicCones_ScalingAlgebra
import Definitions.hex_cc.hex_fb.Def_OAI_Analysis_HyperbolicCones_FiniteTopology
import Definitions.hex_8e.hex_9d.Def_OAI_Analysis_HyperbolicCones_PencilLimit
import Definitions.hex_cb.hex_36.Def_OAI_Analysis_HyperbolicCones_Coordinates
import Definitions.hex_61.hex_0d.Def_OAI_Analysis_HyperbolicCones_ConeMatrix
import Definitions.hex_e0.hex_c2.Def_OAI_Analysis_HyperbolicCones_GramProjection
import Definitions.hex_e3.hex_1e.Def_OAI_Analysis_HyperbolicCones_KernelSmooth
import Definitions.hex_ff.hex_71.Def_OAI_Analysis_HyperbolicCones_TangentBasic

open OAI OAI.Paper256
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix Filter Topology
universe u

theorem OAI.Paper256.inverse_sqrt_affine_scalar_tendsto (μ : ℝ) (hμ : 0 ≤ μ) :
    Tendsto (fun t : ℝ => (Real.sqrt (1 + (t - 1) * μ))⁻¹) atTop
      (𝓝 (if μ = 0 then 1 else 0)) := by sorry
