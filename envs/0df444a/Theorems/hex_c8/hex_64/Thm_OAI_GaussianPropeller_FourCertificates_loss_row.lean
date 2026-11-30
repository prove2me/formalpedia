-- Prove2me | Theorems.hex_c8.hex_64.Thm_OAI_GaussianPropeller_FourCertificates_loss_row
-- name    : OAI.GaussianPropeller.FourCertificates.loss_row
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T06:52:56.01326+00:00
-- url     : https://prove2.me/theorems/c8642296-1925-4167-a995-ac50eb298b3d
-- title:
--   A single certificate row excluding a loss constraint
-- statement:
--   Let $p(x)$ be the standard normal tail probability and $L(x)=p(x)^2G(x)$ the loss function, where $G=\lambda(\lambda-x)$ and $\lambda$ is the inverse Mills ratio. Let $0\le\ell\le r$, $x\ge0$, $q\ge0$, $v\ge0$ with $1-\frac43\ell^2\le v^2$, and suppose:
--
--   - $u(1+v)<\frac9{8\cdot3.1416}\,\ell^2$;
--   - $L(q)\le u$;
--   - $p(x)\le p(q)$.
--
--   Then the loss constraint
--   $$
--   \frac9{8\pi}\cdot\frac{r^2}{1+\sqrt{1-\frac43r^2}}\le L(x)
--   $$
--   fails. Each row of a numerical table is checked by this lemma.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/GaussianPropeller/QuarticCertificates.lean#L44-L70

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_e2.hex_23.Def_OAI_Probability_GaussianPropeller_Moments
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_2c.hex_51.Def_OAI_Probability_GaussianPropeller_Deletion
import Definitions.hex_59.hex_fd.Def_OAI_Probability_GaussianPropeller_Translation
import Definitions.hex_0d.hex_f3.Def_OAI_Probability_GaussianPropeller_HeatConvolution
import Definitions.hex_df.hex_70.Def_OAI_Probability_GaussianPropeller_Quantile
import Definitions.hex_3f.hex_99.Def_OAI_Probability_GaussianPropeller_QuantileCalculus
import Definitions.hex_dd.hex_04.Def_OAI_Probability_GaussianPropeller_HeatMaximum
import Definitions.hex_a7.hex_3f.Def_OAI_Probability_GaussianPropeller_SmoothedConcavity
import Definitions.hex_22.hex_d5.Def_OAI_Probability_GaussianPropeller_SoftMinimum
import Definitions.hex_8d.hex_80.Def_OAI_Probability_GaussianPropeller_ConeConcavity
import Definitions.hex_b3.hex_22.Def_OAI_Probability_GaussianPropeller_OneCell
import Definitions.hex_ee.hex_fc.Def_OAI_Probability_GaussianPropeller_Mills
import Definitions.hex_b7.hex_ac.Def_OAI_Probability_GaussianPropeller_Taylor
import Definitions.hex_34.hex_1c.Def_OAI_Probability_GaussianPropeller_ProbabilityBounds
import Definitions.hex_4a.hex_f2.Def_OAI_Probability_GaussianPropeller_Attainment
import Definitions.hex_7e.hex_a1.Def_OAI_Probability_GaussianPropeller_PairIntegral
import Definitions.hex_18.hex_d7.Def_OAI_Probability_GaussianPropeller_ResidualBounds
import Definitions.hex_16.hex_62.Def_OAI_Probability_GaussianPropeller_Polar
import Definitions.hex_e6.hex_9c.Def_OAI_Probability_GaussianPropeller_CapIntegral
import Definitions.hex_83.hex_37.Def_OAI_Probability_GaussianPropeller_Coordinates
import Definitions.hex_6c.hex_92.Def_OAI_Probability_GaussianPropeller_CapBounds
import Definitions.hex_a3.hex_58.Def_OAI_Probability_GaussianPropeller_CapNumeric
import Definitions.hex_4a.hex_67.Def_OAI_Probability_GaussianPropeller_Geometry
import Definitions.hex_7d.hex_53.Def_OAI_Probability_GaussianPropeller_QuarticCertificates

open OAI OAI.GaussianPropeller OAI.GaussianPropeller.FourCertificates
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
open OneCell ProbabilityBounds Mills Taylor

theorem OAI.GaussianPropeller.FourCertificates.loss_row {r x lo q v u : ℝ} (hlo:0≤lo) (hr:lo≤r) (hx:0≤x)
    (hq:0≤q) (hv:0≤v) (hs:1-(4/3:ℝ)*lo^2≤v^2)
    (hnum : u*(1+v) < (9/(8*(31416/10000:ℝ)))*lo^2)
    (hL:loss q≤u) (hP:p x≤p q)
    (h : (9/(8*Real.pi))*r^2/(1+Real.sqrt (1-(4/3:ℝ)*r^2))≤loss x) : False := by sorry
