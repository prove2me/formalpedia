-- Prove2me | Theorems.hex_7f.hex_d4.Thm_QuantumXY_Refined_Cert_full_cover
-- name    : QuantumXY.Refined.Cert.full_cover
-- status  : Proved
-- author  : @alingalatan
-- created : 2026-12-18T20:18:31.4436+00:00
-- url     : https://prove2.me/theorems/7fd408ec-e1ff-5fc1-801e-8eab2d79ffd4
-- title:
--   Complete integer subdivision of the quantum XY edge domain
-- statement:
--   Write $B$ for the following closed box in the five coordinates $(1+t,y,v,q,r)$, with integer endpoints measured in millionths.
--   $$
--   10^6 B=[0,2000000]\times [0,1000000]\times [0,1000000]\times [0,1000000]\times [0,1000000].
--   $$
--   The integer subdivision predicate $\operatorname{Cover}(B)$ holds. In other words, the box admits a finite subdivision whose terminal witnesses pass the reference integer tests from §7 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811). This statement concerns the certificate itself. The real-variable soundness theorem separately interprets each accepted test.
--
--   This is the root box used in the uniform edge comparison.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FullCover.lean#L24468-L24471

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
open QuantumXY.Refined.Cert

theorem QuantumXY.Refined.Cert.full_cover : Cover root := by sorry
