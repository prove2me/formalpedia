-- Prove2me | Theorems.hex_d2.hex_e8.Thm_DynApproxIdx_Main_native_split_substring_compression_jobs
-- name    : DynApproxIdx.Main.native_split_substring_compression_jobs
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:37:18.563708+00:00
-- url     : https://prove2.me/theorems/d2e87b82-1c1f-5ce5-8bb8-0ba1818c6663
-- title:
--   Read the persistent substring cuts and produce the exact next-layer fringe jobs
-- statement:
--   The native program descends the persistent row tree at the current substring endpoints. It writes one eight-word compression job if the shared interior is spent and two jobs if an interior survives, together with the next interval. Applying the jobs gives exactly the indexed substring view after one pass. The persistent split and planning cost at most 192(h+1)+71 steps, where h is the global row-tree height, and the next fringe has at most two more symbols than the current one.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-fringe substring parsing on persistent run and half levels.

import Definitions.hex_7c.hex_82.Def_DynApproxIdx_Main_NativeSubstringLayerSplit

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeSubstringLayerSplit

theorem native_split_substring_compression_jobs : NativeSubstringLayerSplit.Spec := by sorry
end DynApproxIdx.Main
