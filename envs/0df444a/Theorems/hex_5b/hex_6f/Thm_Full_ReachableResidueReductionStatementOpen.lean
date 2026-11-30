-- Prove2me | Theorems.hex_5b.hex_6f.Thm_Full_ReachableResidueReductionStatementOpen
-- name    : Full.ReachableResidueReductionStatementOpen
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:20:05.511417+00:00
-- url     : https://prove2.me/theorems/5b6f61e9-5550-5449-bbd4-dc2aeac109f0
-- title:
--   Residue reduction on reachable support of a layered ROABP
-- statement:
--   For an explicit n-layer, width-W ROABP over F₂, each layer has an edge univariate polynomial in its own variable, and each complete source-to-sink vertex sequence contributes the product of its selected edge coefficients. The formal coefficient of an exponent vector is the sum of these path products. Reachability means that at least one source-to-sink path has a nonzero selected coefficient product. For nonnegative integer weights on variables, filter according to the residue of the weighted exponent sum. Given positive d and m with d dividing m, suppose the modulus-m decision is constant among reachable exponent vectors in each modulus-d residue class. Define the reduced modulus-d predicate to accept a class exactly when it contains a reachable exponent accepted modulo m. Then at every exponent vector, the filtered formal coefficients agree. Empty reachable classes have no effect, and cancellations in the path sum are allowed. For n=0, there are no edges or variables; the unique vertex sequence is a source-to-sink path exactly when source equals sink, with empty path product 1.
-- source:
--   MIG:f2-pit.md; source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Definitions.hex_1c.hex_41.Def_ReachableResidueReductionOnSupport

theorem Full.ReachableResidueReductionStatementOpen : Full.ReachableResidueReductionStatement := by sorry
