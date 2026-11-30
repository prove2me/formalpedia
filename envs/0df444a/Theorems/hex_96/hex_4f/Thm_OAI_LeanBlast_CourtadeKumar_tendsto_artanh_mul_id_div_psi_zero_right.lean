-- Prove2me | Theorems.hex_96.hex_4f.Thm_OAI_LeanBlast_CourtadeKumar_tendsto_artanh_mul_id_div_psi_zero_right
-- name    : OAI.LeanBlast.CourtadeKumar.tendsto_artanh_mul_id_div_psi_zero_right
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:03:48.097797+00:00
-- url     : https://prove2.me/theorems/964ffc84-0994-4b28-a695-426d9cd85a8f
-- title:
--   $u\operatorname{artanh}u/\psi(u)\to2$ as $u\to0^+$
-- statement:
--   Let $\psi(v)=\frac{1+v}{2}\log(1+v)+\frac{1-v}{2}\log(1-v)$. Then
--   $$
--   \lim_{u\to0^+}\frac{u\operatorname{artanh}u}{\psi(u)}=2 .
--   $$
--
--   Near $u=0$ both numerator and denominator behave quadratically, $u\operatorname{artanh}u\sim u^2$ and $\psi(u)\sim u^2/2$. This limit identifies the derivative $r'(0)=2$ of $r(s)=\psi^{-1}(s)\operatorname{artanh}\psi^{-1}(s)$ at the endpoint.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/EndpointLimits.lean#L39-L71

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

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open Filter Set
open scoped Topology

theorem OAI.LeanBlast.CourtadeKumar.tendsto_artanh_mul_id_div_psi_zero_right :
    Tendsto (fun u : ℝ => (u * Real.artanh u) / psi u) (𝓝[>] 0) (𝓝 2) := by sorry
