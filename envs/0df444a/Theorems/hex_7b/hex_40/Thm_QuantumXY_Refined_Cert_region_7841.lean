-- Prove2me | Theorems.hex_7b.hex_40.Thm_QuantumXY_Refined_Cert_region_7841
-- name    : QuantumXY.Refined.Cert.region_7841
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:15:08.272085+00:00
-- url     : https://prove2.me/theorems/7b40fa69-39af-57b7-8bb8-728d7f554a12
-- title:
--   Quantum XY subdivision certificate for region 7841
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1750000]\times [500000,1000000]\times [0,1000000]\times [500000,1000000]\times [0,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 7841 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L23544-L23545

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_7841 : Cover ⟨1500000,1750000,500000,1000000,0,1000000,500000,1000000,0,1000000⟩ := by sorry
