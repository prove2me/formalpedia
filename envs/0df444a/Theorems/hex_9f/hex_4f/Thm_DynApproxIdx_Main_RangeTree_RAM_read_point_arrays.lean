-- Prove2me | Theorems.hex_9f.hex_4f.Thm_DynApproxIdx_Main_RangeTree_RAM_read_point_arrays
-- name    : DynApproxIdx.Main.RangeTree.RAM.read_point_arrays
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:47:17.081691+00:00
-- url     : https://prove2.me/theorems/9f4f4a3c-c2d1-55fc-8574-a9dcafba7354
-- title:
--   Read the point array in linear time
-- statement:
--   For any sequence of $n$ triples bounded by $\sigma$, the input pass consumes the sequence, records both coordinates at their original identifiers, and initializes an identifier array in input order. Its cost is at most $3+8n$ source steps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem read_point_arrays : ∀ (pts : Points) (σ : ℕ), BoundedWords (pointWords pts) σ →
    BRun (cap σ) inputArrays (zeroInput pts) (3+8*pts.length) (InputPrefix pts pts.length) := by sorry

end DynApproxIdx.Main.RangeTree.RAM
