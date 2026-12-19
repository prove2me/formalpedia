-- Prove2me | Theorems.hex_ce.hex_b9.Thm_QuantumXY_Refined_Cert_region_1976
-- name    : QuantumXY.Refined.Cert.region_1976
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:03:15.940353+00:00
-- url     : https://prove2.me/theorems/ceb9c687-2b18-5b0e-b24d-e513a38f5ba6
-- title:
--   Quantum XY subdivision certificate for region 1976
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1375000,1437500]\times [500000,580403]\times [500000,625000]\times [416687,1000000]\times [375020,437523].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 1976 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L5949-L5950

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_1976 : Cover ⟨1375000,1437500,500000,580403,500000,625000,416687,1000000,375020,437523⟩ := by sorry
