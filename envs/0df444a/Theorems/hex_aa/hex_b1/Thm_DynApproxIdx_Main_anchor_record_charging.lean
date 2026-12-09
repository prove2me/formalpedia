-- Prove2me | Theorems.hex_aa.hex_b1.Thm_DynApproxIdx_Main_anchor_record_charging
-- name    : DynApproxIdx.Main.anchor_record_charging
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:42:53.813605+00:00
-- url     : https://prove2.me/theorems/aab1a810-3f28-5ec5-991f-d6d3f45265c0
-- title:
--   Charging anchored records, local hits, and block recovery to occurrence positions
-- statement:
--   For s split slots, h parse levels and error threshold k, the number of returned records is at most N·s·h·(2k+1), where N is the number of occurrences. Assign each record a true start whose split is within k positions of the text anchor. If each short window reports at most 4k+1 starts and the extended blocks satisfy the marked-recovery geometry, then all records, short-window hits, processed blocks and extended-block hits together number at most [s·h·(2k+1)·(4k+2)+5]·N.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, lines 1899–1911 and 1947–75. The constants record each enumerated category separately.

import Definitions.hex_b5.hex_5d.Def_DynApproxIdx_Main_AnchorRAM

namespace DynApproxIdx.Main

theorem anchor_record_charging (k t m : ℕ) (A : Finset ℕ) (a : AnchorTrace)
    (g : AnchorGeometry k A a) (h : RecoveryGeometry t m A a.seeds a.raw) :
    a.records.card ≤ A.card * a.slots * a.levels * (2*k+1) ∧
      a.work t m ≤ a.fanout k * A.card := by sorry

end DynApproxIdx.Main
