-- Prove2me | Theorems.hex_5d.hex_32.Thm_QuantumXY_Refined_Cert_region_5681
-- name    : QuantumXY.Refined.Cert.region_5681
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:14:05.22215+00:00
-- url     : https://prove2.me/theorems/5d32f1ed-3744-5002-8035-26e357108ebe
-- title:
--   Quantum XY subdivision certificate for region 5681
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,2000000]\times [0,1000000]\times [0,1000000]\times [375000,500000]\times [0,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 5681 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L17064-L17065

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_5681 : Cover ⟨1500000,2000000,0,1000000,0,1000000,375000,500000,0,1000000⟩ := by sorry
