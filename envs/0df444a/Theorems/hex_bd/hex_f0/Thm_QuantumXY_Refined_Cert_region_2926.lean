-- Prove2me | Theorems.hex_bd.hex_f0.Thm_QuantumXY_Refined_Cert_region_2926
-- name    : QuantumXY.Refined.Cert.region_2926
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:05:52.074482+00:00
-- url     : https://prove2.me/theorems/bdf0650b-fa98-5161-af83-30301ab433e7
-- title:
--   Quantum XY subdivision certificate for region 2926
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,2000000]\times [0,500000]\times [500000,750000]\times [312500,375000]\times [281250,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 2926 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L8799-L8800

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_2926 : Cover ⟨1500000,2000000,0,500000,500000,750000,312500,375000,281250,1000000⟩ := by sorry
