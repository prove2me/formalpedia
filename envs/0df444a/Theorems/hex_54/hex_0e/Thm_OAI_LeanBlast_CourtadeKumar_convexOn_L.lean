-- Prove2me | Theorems.hex_54.hex_0e.Thm_OAI_LeanBlast_CourtadeKumar_convexOn_L
-- name    : OAI.LeanBlast.CourtadeKumar.convexOn_L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:16:41.602809+00:00
-- url     : https://prove2.me/theorems/540e7265-e810-41f1-8c46-d1caedfde379
-- title:
--   The gap function $L(x)=r(\log2-x)-2(\log2-x)$ is convex on $(0,\infty)$
-- statement:
--   Let $\psi(v)=\frac{1+v}{2}\log(1+v)+\frac{1-v}{2}\log(1-v)$, a strictly increasing bijection $[0,1]\to[0,\log2]$ with inverse $\psi^{-1}$, and $h(v)=\log2-\psi(v)$. Let $r(s)=\psi^{-1}(s)\operatorname{artanh}\psi^{-1}(s)$, and define $L(x)=r(\log2-x)-2(\log2-x)$ for $0<x<\log2$ and $L(x)=0$ otherwise. Then $L$ is convex on $(0,\infty)$: for $x,y>0$ and $a,b\ge0$ with $a+b=1$,
--   $$
--   L(ax+by)\le a\,L(x)+b\,L(y).
--   $$
--
--   Convexity of $L$ allows Jensen's inequality to be applied to the dissipation–entropy comparison at each step of the induction on dimension.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/LShape.lean#L32-L55

import Mathlib
import Definitions.hex_fa.hex_06.Def_CourtadeKumar
import Definitions.hex_d3.hex_3c.Def_OAI_Combinatorics_GotsmanLinial_Model__CourtadeKumar
import Definitions.hex_3a.hex_d9.Def_OAI_Combinatorics_GotsmanLinial_Statement__CourtadeKumar
import Definitions.hex_ac.hex_83.Def_OAI_InformationTheory_BooleanNoise_Basic
import Definitions.hex_d5.hex_22.Def_OAI_InformationTheory_BooleanNoise_FiniteNoise
import Definitions.hex_3b.hex_60.Def_OAI_InformationTheory_BooleanNoise_Statement
import Definitions.hex_0a.hex_a3.Def_OAI_InformationTheory_BooleanNoise_EntropyScalars
import Definitions.hex_83.hex_ab.Def_OAI_InformationTheory_BooleanNoise_FiniteDistribution
import Definitions.hex_bd.hex_83.Def_OAI_InformationTheory_BooleanNoise_Attainment
import Definitions.hex_7a.hex_7a.Def_OAI_InformationTheory_BooleanNoise_Rearrangement
import Definitions.hex_da.hex_60.Def_OAI_InformationTheory_BooleanNoise_CurvatureCertificates
import Definitions.hex_ad.hex_86.Def_OAI_InformationTheory_BooleanNoise_ComparisonEstimates
import Definitions.hex_fc.hex_d7.Def_OAI_InformationTheory_BooleanNoise_InverseScalars
import Definitions.hex_de.hex_95.Def_OAI_InformationTheory_BooleanNoise_EntropySeries
import Definitions.hex_c6.hex_2a.Def_OAI_InformationTheory_BooleanNoise_EntropyBounds
import Definitions.hex_27.hex_70.Def_OAI_InformationTheory_BooleanNoise_MediumCurvature
import Definitions.hex_65.hex_17.Def_OAI_InformationTheory_BooleanNoise_CurvatureBounds
import Definitions.hex_28.hex_4e.Def_OAI_InformationTheory_BooleanNoise_LRegularity

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open Set

theorem OAI.LeanBlast.CourtadeKumar.convexOn_L : ConvexOn ℝ (Ioi 0) L := by sorry
