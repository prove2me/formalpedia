-- Prove2me | Theorems.hex_6c.hex_53.Thm_OAI_TriangularHilbert_Heat_integral_oddWindow_triple
-- name    : OAI.TriangularHilbert.Heat.integral_oddWindow_triple
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T02:00:34.400215+00:00
-- url     : https://prove2.me/theorems/6c5339df-aec9-4292-b0fd-e2789a4e65eb
-- title:
--   Triple convolution of odd Gaussian windows
-- statement:
--   The odd window is $\omega_s(t)=\frac{t}{\sqrt s}\phi_s(t)$ and the signed kernel is $\kappa_s(t)=\frac{t^3/27-ts/3}{s\sqrt s}\phi_{3s}(t)$, with $\phi_\sigma$ the centred Gaussian density of variance $\sigma$. For $s>0$ and $a,b,c\in\mathbb R$,
--   $$
--   \int_{\mathbb R^2}\omega_s(a-z_1)\,\omega_s(b-z_2)\,\omega_s(c+z_1+z_2)\,dz=\kappa_s(a+b+c).
--   $$
--
--   Integrating the three odd windows over the plane of centres produces the signed cubic kernel evaluated at the cyclic sum.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/TriangularHilbert/SignedConvolution.lean#L75-L93

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution

open OAI OAI.TriangularHilbert OAI.TriangularHilbert.Heat
open MeasureTheory

theorem OAI.TriangularHilbert.Heat.integral_oddWindow_triple {s : ℝ} (hs : 0 < s) (a b c : ℝ) :
    (∫ z : ℝ×ℝ, oddWindow s (a-z.1)*oddWindow s (b-z.2)*oddWindow s (c+z.1+z.2)) =
      signedKernel s (a+b+c) := by sorry
