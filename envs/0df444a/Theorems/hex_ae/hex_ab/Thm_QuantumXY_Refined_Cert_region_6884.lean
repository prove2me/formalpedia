-- Prove2me | Theorems.hex_ae.hex_ab.Thm_QuantumXY_Refined_Cert_region_6884
-- name    : QuantumXY.Refined.Cert.region_6884
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:09:26.770562+00:00
-- url     : https://prove2.me/theorems/aeabf0f6-d3d3-58c4-83b2-89b3041547ff
-- title:
--   Quantum XY subdivision certificate for region 6884
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1750000]\times [500000,750000]\times [500000,1000000]\times [500000,1000000]\times [375020,450024].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 6884 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L20673-L20674

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_6884 : Cover ⟨1500000,1750000,500000,750000,500000,1000000,500000,1000000,375020,450024⟩ := by sorry
