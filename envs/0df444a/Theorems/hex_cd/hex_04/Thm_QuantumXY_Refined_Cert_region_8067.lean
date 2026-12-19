-- Prove2me | Theorems.hex_cd.hex_04.Thm_QuantumXY_Refined_Cert_region_8067
-- name    : QuantumXY.Refined.Cert.region_8067
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:11:14.794865+00:00
-- url     : https://prove2.me/theorems/cd04e9d3-de49-5e53-8998-9c3e9d6be7f1
-- title:
--   Quantum XY subdivision certificate for region 8067
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1750000,1875000]\times [500000,750000]\times [500000,1000000]\times [500000,1000000]\times [363665,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 8067 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L24222-L24223

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_8067 : Cover ⟨1750000,1875000,500000,750000,500000,1000000,500000,1000000,363665,1000000⟩ := by sorry
