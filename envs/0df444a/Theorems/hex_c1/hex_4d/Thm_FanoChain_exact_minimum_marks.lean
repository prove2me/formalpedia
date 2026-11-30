-- Prove2me | Theorems.hex_c1.hex_4d.Thm_FanoChain_exact_minimum_marks
-- name    : FanoChain.exact_minimum_marks
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-29T12:26:18.514328+00:00
-- url     : https://prove2.me/theorems/c14d7e18-cc23-4d5d-a822-9d1316a2b060
-- title:
--   Exact minimum marking cost of the ordered Fano block transfer chain
-- statement:
--   Consider a chain of $k\geq 1$ ordered Fano blocks. The first port is the anchor. Each block has six edges that may be marked individually. The final closing edge may also be marked; every mark costs one. Propagate the set of possible port types along the chain using the classified six-edge block relation, then test the free or marked closing column of the last block. The minimum cost that blocks every port path is $6$ for $k=1$ and $6k-2$ for $k\geq2$. The Lean parameter $n=k-1$ counts blocks before the terminal block. This is a statement about the classified port-transfer model, not about the size or degree of arbitrary IPS certificates.
-- source:
--   TradeCatLabs, P06, Ordered four-regular Fano chain, section 4 (all-length minimum), research revision ebb73b45440d942cd7b502b0edee1edd3120eb4b. Local table classification: https://prove2.me/theorems/27eb9e2d-32c9-51d7-b324-89b052e6e34a.

import Definitions.hex_1f.hex_2f.Def_FanoChainMarking

theorem FanoChain.exact_minimum_marks (n : Nat) : FanoChain.Minimum n (if n = 0 then 6 else 6*n+4) := by sorry
