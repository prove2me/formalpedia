-- Prove2me | Theorems.hex_92.hex_47.Thm_QuantumXY_Refined_Cert_region_5627
-- name    : QuantumXY.Refined.Cert.region_5627
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:10:33.11811+00:00
-- url     : https://prove2.me/theorems/92477d4f-9a1e-535f-bfcd-6cfeaa04b777
-- title:
--   Quantum XY subdivision certificate for region 5627
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[1500000,1750000]\times [500000,750000]\times [500000,750000]\times [437500,500000]\times [437500,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This region is the output of join 5627 in the published subdivision.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L16902-L16903

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.region_5627 : Cover ⟨1500000,1750000,500000,750000,500000,750000,437500,500000,437500,1000000⟩ := by sorry
