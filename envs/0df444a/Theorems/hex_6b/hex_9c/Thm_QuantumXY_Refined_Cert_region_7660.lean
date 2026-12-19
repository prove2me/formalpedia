-- Prove2me | Theorems.hex_6b.hex_9c.Thm_QuantumXY_Refined_Cert_region_7660
-- name    : QuantumXY.Refined.Cert.region_7660
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:11:54.305862+00:00
-- url     : https://prove2.me/theorems/6b9c8e8b-31c1-520b-98bd-8e8d0118ad8d
-- title:
--   Quantum XY subdivision certificate for region 7660
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1625000,1750000]\times [500000,625000]\times [500000,750000]\times [500000,1000000]\times [450024,525028].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 7660 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L23001-L23002

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_7660 : Cover ⟨1625000,1750000,500000,625000,500000,750000,500000,1000000,450024,525028⟩ := by sorry
