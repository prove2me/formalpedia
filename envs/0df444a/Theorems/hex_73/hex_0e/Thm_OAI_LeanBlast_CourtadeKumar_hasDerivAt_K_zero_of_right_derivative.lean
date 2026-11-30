-- Prove2me | Theorems.hex_73.hex_0e.Thm_OAI_LeanBlast_CourtadeKumar_hasDerivAt_K_zero_of_right_derivative
-- name    : OAI.LeanBlast.CourtadeKumar.hasDerivAt_K_zero_of_right_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:19:04.981261+00:00
-- url     : https://prove2.me/theorems/730e0f9c-836f-455e-af01-e2b1c1ec913c
-- title:
--   If $r(s)-2s$ has right derivative $0$ at $0$, then $K'(0)=0$
-- statement:
--   Let $g(s)=r(s)-2s$, where $r(s)=\psi^{-1}(s)\operatorname{artanh}\psi^{-1}(s)$. Let $K$ be $0$ on $(-\infty,0]$, equal to $g$ on $(0,s_0]$ with $s_0=\psi(1/5)$, and linear beyond. Assume that $g$, restricted to $[0,\infty)$, has derivative $0$ at $0$:
--   $$
--   \lim_{s\to0^+}\frac{g(s)-g(0)}{s}=0 .
--   $$
--   Then $K$ is differentiable at $0$ with $K'(0)=0$.
--
--   Combined with differentiability at positive points, this makes $K$ differentiable on all of $\mathbb{R}$. The hypothesis is the endpoint behaviour $r'(0^+)=2$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/KRegularity.lean#L98-L112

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
import Definitions.hex_cb.hex_1a.Def_OAI_InformationTheory_BooleanNoise_SemigroupFlow
import Definitions.hex_3d.hex_1d.Def_OAI_InformationTheory_BooleanNoise_CubeSplits

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open Set Filter
open scoped Topology

theorem OAI.LeanBlast.CourtadeKumar.hasDerivAt_K_zero_of_right_derivative
    (hzero : HasDerivWithinAt rGap 0 (Ici 0) 0) : HasDerivAt K 0 0 := by sorry
