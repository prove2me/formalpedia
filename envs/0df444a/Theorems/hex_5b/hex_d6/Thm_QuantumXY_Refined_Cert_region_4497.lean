-- Prove2me | Theorems.hex_5b.hex_d6.Thm_QuantumXY_Refined_Cert_region_4497
-- name    : QuantumXY.Refined.Cert.region_4497
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:08:09.01702+00:00
-- url     : https://prove2.me/theorems/5bd6c71f-63a9-5dbc-ba5f-204592b51ceb
-- title:
--   Quantum XY subdivision certificate for region 4497
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,2000000]\times [500000,1000000]\times [0,500000]\times [437500,500000]\times [375000,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 4497 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L13512-L13513

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_4497 : Cover ⟨1500000,2000000,500000,1000000,0,500000,437500,500000,375000,1000000⟩ := by sorry
