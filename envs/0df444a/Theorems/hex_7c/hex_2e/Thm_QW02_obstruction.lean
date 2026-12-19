-- Prove2me | Theorems.hex_7c.hex_2e.Thm_QW02_obstruction
-- name    : QW02.obstruction
-- status  : Proved
-- author  : @mprotti
-- created : 2026-12-19T15:46:06.714118+00:00
-- url     : https://prove2.me/theorems/7c2e8df7-ea47-55f1-aaa9-3050be7b0395
-- title:
--   No common encoder for the full path and anchor
-- statement:
--   For any prime $p$ and $L\ge2$, let $H=\{A,0,\ldots,L\}$. For every finite trace-preserving Kraus encoder of one logical site into the $L+3$ input sites, there is an $h\in H$ for which no trace-preserving joint decoder on the two returned sites recovers every complex $p\times p$ matrix. The failing history may depend on the encoder. Decoders may depend on the history.
-- source:
--   Common quantum encoders for n histories. Private AI-assisted research note prepared for Matthew Protti, 17 December 2026, Theorem 2, pages 3 and 5.

import Definitions.hex_ab.hex_0d.Def_QW02_coverable

namespace QW02
open PathBranches PathJoint
open scoped Matrix

theorem obstruction (p L : ℕ) [Fact p.Prime] (hL : 2 ≤ L) :
    ¬ coverable (L := L) p Set.univ := by sorry

end QW02
