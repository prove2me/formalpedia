-- Prove2me | Theorems.hex_4a.hex_d1.Thm_WeightedThreeSetPacking_Main_encodeInput_injective
-- name    : WeightedThreeSetPacking.Main.encodeInput_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:00:23.670322+00:00
-- url     : https://prove2.me/theorems/4ad138de-3caa-52b5-844d-385c03c18004
-- title:
--   The binary input encoding of weighted 3-set packing instances is injective
-- statement:
--   Let $\mathrm{enc}_{\mathrm{in}}$ be the binary encoding of an input instance $I$ of maximum weight 3-set packing: the number of records, followed by each record $(F,p,q)$ (ground set $F$ as a length-prefixed list of labels, numerator $p$, denominator $q$), every natural number written in the self-delimiting code $1^{\ell}\,0\,b$ where $b$ is its little-endian binary expansion of length $\ell$. Then
--
--   $$\mathrm{enc}_{\mathrm{in}}(I)=\mathrm{enc}_{\mathrm{in}}(J)\ \Longrightarrow\ I=J .$$
--
--   Injectivity is what makes $\mathrm{enc}_{\mathrm{in}}$ an admissible input representation for Turing-machine complexity statements (an embedding into bit strings), as required to state that the Tong–Xu algorithm runs in polynomial time.
-- source:
--   Tong and Xu, Breaking the 3/2 Barrier for Maximum Weight 3-Set Packing, arXiv:2610.10036v1, §3 p. 6 (input encoding) and §4.3 pp. 25–26 (Turing-machine implementation)

import Definitions.hex_b0.hex_b3.Def_WeightedThreeSetPacking_Main_Input

namespace WeightedThreeSetPacking.Main

theorem encodeInput_injective : Function.Injective encodeInput := by sorry

end WeightedThreeSetPacking.Main
