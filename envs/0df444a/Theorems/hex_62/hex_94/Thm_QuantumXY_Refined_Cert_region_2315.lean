-- Prove2me | Theorems.hex_62.hex_94.Thm_QuantumXY_Refined_Cert_region_2315
-- name    : QuantumXY.Refined.Cert.region_2315
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:04:05.619508+00:00
-- url     : https://prove2.me/theorems/6294439e-bfb7-5b92-b4e0-bf5c5cc601c2
-- title:
--   Quantum XY subdivision certificate for region 2315
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1375000,1500000]\times [500000,660807]\times [500000,625000]\times [416687,1000000]\times [437523,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 2315 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L6966-L6967

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_2315 : Cover ⟨1375000,1500000,500000,660807,500000,625000,416687,1000000,437523,1000000⟩ := by sorry
