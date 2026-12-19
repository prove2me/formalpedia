-- Prove2me | Theorems.hex_a0.hex_48.Thm_QuantumXY_Refined_Cert_region_4750
-- name    : QuantumXY.Refined.Cert.region_4750
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:07:06.740116+00:00
-- url     : https://prove2.me/theorems/a048273c-68ce-5ee2-989f-faf9185144f9
-- title:
--   Quantum XY subdivision certificate for region 4750
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1625000]\times [250000,500000]\times [500000,750000]\times [437500,500000]\times [437500,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 4750 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L14271-L14272

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_4750 : Cover ⟨1500000,1625000,250000,500000,500000,750000,437500,500000,437500,1000000⟩ := by sorry
