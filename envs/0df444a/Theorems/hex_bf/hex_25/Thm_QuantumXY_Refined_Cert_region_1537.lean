-- Prove2me | Theorems.hex_bf.hex_25.Thm_QuantumXY_Refined_Cert_region_1537
-- name    : QuantumXY.Refined.Cert.region_1537
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:04:50.820105+00:00
-- url     : https://prove2.me/theorems/bf251ec0-790f-5c0f-963f-37e6b9caf76b
-- title:
--   Quantum XY subdivision certificate for region 1537
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1250000,1500000]\times [500000,660807]\times [0,1000000]\times [416687,1000000]\times [250013,375020].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 1537 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L4632-L4633

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_1537 : Cover ⟨1250000,1500000,500000,660807,0,1000000,416687,1000000,250013,375020⟩ := by sorry
