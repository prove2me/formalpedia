-- Prove2me | Theorems.hex_8d.hex_04.Thm_QuantumXY_Refined_Cert_region_7170
-- name    : QuantumXY.Refined.Cert.region_7170
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:09:53.439046+00:00
-- url     : https://prove2.me/theorems/8d047179-c90c-57cd-82f7-cb09ae3c7651
-- title:
--   Quantum XY subdivision certificate for region 7170
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1625000,1750000]\times [500000,750000]\times [250000,500000]\times [500000,1000000]\times [450024,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 7170 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L21531-L21532

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_7170 : Cover ⟨1625000,1750000,500000,750000,250000,500000,500000,1000000,450024,1000000⟩ := by sorry
