-- Prove2me | Theorems.hex_8c.hex_3f.Thm_WeightedThreeSetPacking_Main_encodeOutput_injective
-- name    : WeightedThreeSetPacking.Main.encodeOutput_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:01:14.397118+00:00
-- url     : https://prove2.me/theorems/8c3f22e9-d03a-4224-8c66-7ff5ef48c568
-- title:
--   The binary output encoding of packings is injective
-- statement:
--   Let $\mathrm{enc}_{\mathrm{out}}$ encode a list $P=(F_1,\dots,F_m)$ of ground sets (each a list of natural-number labels) as the number $m$ followed by the length-prefixed label lists of $F_1,\dots,F_m$, every natural number written in the self-delimiting code $1^{\ell}\,0\,b$ ($b$ its little-endian binary expansion of length $\ell$). Then
--
--   $$\mathrm{enc}_{\mathrm{out}}(P)=\mathrm{enc}_{\mathrm{out}}(Q)\ \Longrightarrow\ P=Q .$$
--
--   This makes $\mathrm{enc}_{\mathrm{out}}$ an admissible output representation for Turing-machine complexity statements about the Tong–Xu algorithm.
-- source:
--   Tong and Xu, Breaking the 3/2 Barrier for Maximum Weight 3-Set Packing, arXiv:2610.10036v1, §3 p. 6 (input encoding) and §4.3 pp. 25–26 (Turing-machine implementation)

import Definitions.hex_b0.hex_b3.Def_WeightedThreeSetPacking_Main_Input

namespace WeightedThreeSetPacking.Main

theorem encodeOutput_injective : Function.Injective encodeOutput := by sorry

end WeightedThreeSetPacking.Main
