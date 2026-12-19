-- Prove2me | Theorems.hex_a5.hex_78.Thm_QuantumXY_Refined_Cert_region_5945
-- name    : QuantumXY.Refined.Cert.region_5945
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:09:12.556534+00:00
-- url     : https://prove2.me/theorems/a578a364-aeb8-5c1a-b967-456f0a5dbdde
-- title:
--   Quantum XY subdivision certificate for region 5945
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1625000]\times [250000,500000]\times [500000,750000]\times [500000,1000000]\times [375000,460242].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 5945 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L17856-L17857

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_5945 : Cover ⟨1500000,1625000,250000,500000,500000,750000,500000,1000000,375000,460242⟩ := by sorry
