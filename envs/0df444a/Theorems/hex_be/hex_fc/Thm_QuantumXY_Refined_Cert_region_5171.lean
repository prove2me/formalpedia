-- Prove2me | Theorems.hex_be.hex_fc.Thm_QuantumXY_Refined_Cert_region_5171
-- name    : QuantumXY.Refined.Cert.region_5171
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:08:21.753802+00:00
-- url     : https://prove2.me/theorems/befc5e09-bcad-590e-a749-1cb25883bf6a
-- title:
--   Quantum XY subdivision certificate for region 5171
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1750000]\times [500000,750000]\times [625000,750000]\times [437500,500000]\times [375000,437500].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 5171 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L15534-L15535

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_5171 : Cover ⟨1500000,1750000,500000,750000,625000,750000,437500,500000,375000,437500⟩ := by sorry
