-- Prove2me | Theorems.hex_d8.hex_3d.Thm_QuantumXY_Refined_Cert_region_7365
-- name    : QuantumXY.Refined.Cert.region_7365
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:10:01.201233+00:00
-- url     : https://prove2.me/theorems/d83d4b8e-8f74-57cc-878c-1f4e74b3c24a
-- title:
--   Quantum XY subdivision certificate for region 7365
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1562500,1625000]\times [500000,625000]\times [500000,625000]\times [500000,1000000]\times [450024,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 7365 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L22116-L22117

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_7365 : Cover ⟨1562500,1625000,500000,625000,500000,625000,500000,1000000,450024,1000000⟩ := by sorry
